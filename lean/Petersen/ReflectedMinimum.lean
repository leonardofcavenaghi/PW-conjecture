import Petersen.EvenGraphMinimum
import Petersen.AmplitudeJets
import Petersen.HessianBound

/-! # Reflection and polarization of a smooth family of moving minima -/

noncomputable section
namespace Petersen.ReflectedMinimum
open MetricFamily Filter Topology Metric
open scoped ContDiff

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

def lowest (K : P → ℝ → V → ℝ) (W : P) (r q : ℝ) := sInf (K W q '' closedBall 0 r)
def quadratic (K : P → ℝ → V → ℝ) (W : P) (r : ℝ) := iteratedDeriv 2 (lowest K W r) 0/2

omit [FiniteDimensional ℝ P] in
private theorem ray_tends (W : P) : Tendsto (fun q : ℝ=>q • W) (𝓝 0) (𝓝 0) := by
  simpa using (continuous_id.smul (continuous_const (y:=W))).tendsto (0:ℝ)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem lowest_eq {K : P → ℝ → V → ℝ} {W : P} {r q : ℝ} {v : V}
    (hv : v∈closedBall 0 r) (hm : IsMinOn (K W q) (closedBall 0 r) v) : lowest K W r q=K W q v := by
  apply IsLeast.csInf_eq
  exact ⟨⟨v,hv,rfl⟩,fun y ⟨x,hx,hy⟩=>hy ▸ hm hx⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem lowest_reflect {K : P → ℝ → V → ℝ} {W W' : P}
    (h : ∀ᶠ q in 𝓝 (0:ℝ),∀ v,K W q (-v)=K W' q v) (r : ℝ) :
    lowest K W' r =ᶠ[𝓝 0] lowest K W r := by
  filter_upwards [h] with q hq
  apply congrArg sInf
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨-v,by simpa using hv,hq v⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨-v,by simpa using hv,by simpa only [neg_neg] using (hq (-v)).symm⟩

/-- A jointly smooth objective defines one bilinear form on all amplitude
directions. Reflection preserves its quadratic form, and a reflection-even
ray with identically flat central value lies in its zero set. -/
theorem bilinear_of_rays {K : P → ℝ → V → ℝ}
    (hext : ∃ u : P × V → ℝ,ContDiff ℝ ∞ u ∧ ∀ W : P, ∀ᶠ q in 𝓝 (0:ℝ),∀ v,u (q • W,v)=K W q v)
    (hstrict : ∀ᶠ v in 𝓝 (0:V),v≠0 → K 0 0 0<K 0 0 v)
    (hgrowth : ∀ v : V,v≠0 → ∃ c > 0,∀ᶠ q in 𝓝 (0:ℝ),c*q^2≤K 0 0 (q • v)-K 0 0 0)
    (even flip : P → P)
    (hflat : ∀ W,∀ᶠ q in 𝓝 (0:ℝ),K (even W) q 0=0 ∧ ∀ v,K (even W) q (-v)=K (even W) q v)
    (href : ∀ W,∀ᶠ q in 𝓝 (0:ℝ),∀ v,K W q (-v)=K (flip W) q v) :
    ∃ r : ℝ,0<r ∧ ∃ L : P →ₗ[ℝ] P →ₗ[ℝ] ℝ,
      (∀ W,quadratic K W r=L W W) ∧ (∀ W,L (even W) (even W)=0) ∧ ∀ W,L (flip W) (flip W)=L W W := by
  obtain ⟨u,hu,ray⟩ := hext
  have hbg (v : V) : u (0,v)=K 0 0 v := by simpa using (ray 0).self_of_nhds v
  have hs : ∀ᶠ v in 𝓝 (0:V),v≠0 → u (0,0)<u (0,v) := by simpa only [hbg] using hstrict
  have hH := normalHessian_invertible_of_growth hu (0:P) (fun v hv=>by simpa only [hbg] using hgrowth v hv)
  obtain ⟨φ,r,hr,hφ,hsm,hm,hjet⟩ := minimum_amplitude_jets hu hs hH
  let T₂ := iteratedFDeriv ℝ 2 (fun W=>u (W,φ W)) 0
  let L₀ := (MultilinearMap.ofSubsingleton ℝ P _ (0:Fin 1)).symm T₂.toMultilinearMap.curryRight
  let L := (1/2:ℝ) • L₀
  have diag (W : P) : L W W=T₂ (fun _=>W)/2 := by
    have hh : L₀ W W=T₂ (fun _=>W) := by
      change T₂ (Fin.snoc (fun _ : Fin 1=>W) W)=_
      apply congrArg T₂; funext i; fin_cases i <;> rfl
    change (1/2:ℝ)*L₀ W W=_; rw [hh]; ring
  have hmin (W : P) : lowest K W r =ᶠ[𝓝 0] fun q=>u (q • W,φ (q • W)) := by
    filter_upwards [(ray_tends W).eventually hm,ray W] with q hq he
    rw [he]
    exact lowest_eq (ball_subset_closedBall hq.1) (by simpa only [he] using hq.2)
  have heq (W : P) : quadratic K W r=L W W := by
    rw [quadratic,(hmin W).iteratedDeriv_eq 2,hjet,diag]
  refine ⟨r,hr,L,heq,?_,fun W=>?_⟩
  · intro W
    let E := even W
    have hmin₀ : IsLocalMin (fun z=>u (0,z)) 0 := by
      filter_upwards [hs] with v hv
      rcases eq_or_ne v 0 with rfl | hn
      · exact le_rfl
      · exact (hv hn).le
    have hs₀ : normalDifferential u (0,0)=0 := (normalDifferential_eq hu _ _).trans hmin₀.fderiv_eq_zero
    obtain ⟨ψ,_,_,_,hlocal⟩ := stationary_graph hu 0 hs₀ hH
    have hto : Tendsto (fun q : ℝ=>(q • E,φ (q • E))) (𝓝 0) (𝓝 (0,0)) :=
      (ray_tends E).prodMk_nhds ((show Tendsto φ (𝓝 0) (𝓝 0) by simpa only [hφ] using hsm.continuousAt.tendsto).comp (ray_tends E))
    have hto' : Tendsto (fun q : ℝ=>(q • E,(0:V))) (𝓝 0) (𝓝 (0,0)) := (ray_tends E).prodMk_nhds tendsto_const_nhds
    have hz : (fun q : ℝ=>u (q • E,φ (q • E))) =ᶠ[𝓝 0] fun _=>0 := by
      filter_upwards [hto hlocal,hto' hlocal,ray E,(ray_tends E).eventually hm,hflat W] with q hloc hloc₀ he hm hflat
      have hstat := (normalDifferential_eq hu _ _).trans (hm.2.isLocalMin (closedBall_mem_nhds_of_mem hm.1)).fderiv_eq_zero
      have hcent : normalDifferential u (q • E,0)=0 := (normalDifferential_eq hu _ _).trans
        (AngularChart.even_fderiv_zero fun v=>(he _).trans ((hflat.2 v).trans (he _).symm))
      have hq : φ (q • E)=0 := (hloc.mp hstat).symm.trans (hloc₀.mp hcent)
      rw [hq,he]; exact hflat.1
    rw [←heq,quadratic,((hmin E).trans hz).iteratedDeriv_eq 2]
    simp
  · rw [←heq,←heq,quadratic,quadratic,(lowest_reflect (K:=K) (href W) r).iteratedDeriv_eq 2]

end Petersen.ReflectedMinimum
