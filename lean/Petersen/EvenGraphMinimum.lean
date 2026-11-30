import Petersen.EvenTorusMetric
import Petersen.NormalMinimum

/-! # Exact central minimizing graphs for reflection-even metrics -/

noncomputable section
namespace Petersen
open Filter Topology Metric
open scoped ContDiff

/-- If the central plane is stationary for all small parameters, the
nondegenerate minimizing graph of Section 4 is locally the central plane. -/
theorem persistent_central_minimum {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [ProperSpace V]
    {u : P×V → ℝ} (hu : ContDiff ℝ ∞ u) (p : P)
    (hstrict : ∀ᶠ z in 𝓝 (0:V), z≠0 → u (p,0)<u (p,z))
    (hH : (normalHessian u (p,0)).IsInvertible)
    (hs : ∀ᶠ q in 𝓝 p,fderiv ℝ (fun v=>u (q,v)) 0=0) :
    ∃ r : ℝ, 0<r ∧ ∀ᶠ q in 𝓝 p, IsMinOn (fun v=>u (q,v)) (closedBall 0 r) 0 := by
  have hs₀ : normalDifferential u (p,0)=0 := (normalDifferential_eq hu _ _).trans hs.self_of_nhds
  obtain ⟨ψ,_,_,_,he⟩ := stationary_graph hu p hs₀ hH
  obtain ⟨φ,r,hr,hφ,hsm,hm⟩ := smooth_normal_minimum hu p hstrict hH
  have hψ : ∀ᶠ q in 𝓝 p,ψ q=0 := by
    have hto : Tendsto (fun q : P=>(q,(0:V))) (𝓝 p) (𝓝 (p,0)) := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hs,hto he] with q hq hloc
    exact hloc.mp ((normalDifferential_eq hu _ _).trans hq)
  have hto : Tendsto (fun q : P=>(q,φ q)) (𝓝 p) (𝓝 (p,0)) := by
    rw [← hφ]
    exact continuousAt_id.prodMk hsm.continuousAt
  refine ⟨r,hr,?_⟩
  filter_upwards [hψ,hto he,hm] with q hψ hloc hm
  have hh : normalDifferential u (q,φ q)=0 := (normalDifferential_eq hu _ _).trans
    (hm.2.isLocalMin (closedBall_mem_nhds_of_mem hm.1)).fderiv_eq_zero
  have hq : φ q=0 := (hloc.mp hh).symm.trans hψ
  simpa only [hq] using hm.2

/-- Reflection symmetry gives a stationary central plane. If its curvature
vanishes identically, the actual local minimum has zero derivatives of all
orders throughout the family. -/
theorem even_graph_flat_minimum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [ProperSpace V]
    {K : ℝ → V → ℝ} (hext : ∃ u : ℝ×V → ℝ,ContDiff ℝ ∞ u ∧ ∀ᶠ q in 𝓝 0,∀ v,u (q,v)=K q v)
    (hstrict : ∀ᶠ v in 𝓝 (0:V),v≠0 → K 0 0<K 0 v)
    (hH : ∀ u : ℝ×V → ℝ,ContDiff ℝ ∞ u → (∀ v,u (0,v)=K 0 v) → (normalHessian u (0,0)).IsInvertible)
    (heven : ∀ᶠ q in 𝓝 (0:ℝ),∀ v,K q (-v)=K q v) (hzero : ∀ᶠ q in 𝓝 (0:ℝ),K q 0=0) :
    (∃ r : ℝ,0<r ∧ ∀ᶠ q in 𝓝 (0:ℝ),IsMinOn (K q) (closedBall 0 r) 0) ∧
      ∀ n : ℕ,iteratedDeriv n (fun q=>K q 0) 0=0 := by
  obtain ⟨u,hu,he⟩ := hext
  have hd : ∀ᶠ q in 𝓝 (0:ℝ),fderiv ℝ (fun v=>u (q,v)) 0=0 := by
    filter_upwards [he,heven] with q he hs
    exact AngularChart.even_fderiv_zero fun v=>(he _).trans ((hs _).trans (he _).symm)
  have hs : ∀ᶠ v in 𝓝 (0:V),v≠0 → u (0,0)<u (0,v) := by simpa only [he.self_of_nhds] using hstrict
  obtain ⟨r,hr,hm⟩ := persistent_central_minimum hu 0 hs (hH u hu he.self_of_nhds) hd
  refine ⟨⟨r,hr,?_⟩,?_⟩
  · filter_upwards [hm,he] with q hq he
    simpa only [he] using hq
  · intro n
    have hh : (fun q=>K q 0) =ᶠ[𝓝 (0:ℝ)] (fun _=>0) := hzero
    rw [hh.iteratedDeriv_eq n]; simp

end Petersen
