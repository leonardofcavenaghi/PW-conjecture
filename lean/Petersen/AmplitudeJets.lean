import Petersen.AmplitudeDeformation
import Petersen.ReducedJets
import Petersen.NormalMinimum

/-! # The homogeneous Taylor coefficients of the reduced amplitude family -/

noncomputable section
open Filter Topology Metric
open scoped ContDiff
namespace Petersen.MetricFamily

variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A finite-order germ on amplitude space has a representative of the same order. -/
theorem amplitude_germ_extension {m : A → V} (n : ℕ) (hm : ContDiffAt ℝ n m 0) :
    ∃ g : A → V, ContDiff ℝ n g ∧ g =ᶠ[𝓝 0] m := by
  obtain ⟨r,hr,hrm⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hm.eventually (by simp))
  let b : ContDiffBump (0:A) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun x => b x • m x,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.closedBall (0:A) r
    · exact b.contDiff.contDiffAt.smul (hrm hx)
    · apply (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      rw [b.zero_of_le_dist (by exact le_of_not_ge hy),zero_smul]
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [show b x = 1 from hx]

/-- One multilinear form computes the directional derivative on every ray,
including directions supported on several amplitude coordinates. -/
theorem ray_derivative {m : A → V} (n : ℕ) (hm : ContDiffAt ℝ n m 0) (v : A) :
    iteratedDeriv n (fun q : ℝ => m (q • v)) 0 = iteratedFDeriv ℝ n m 0 (fun _ => v) := by
  obtain ⟨g,hg,he⟩ := amplitude_germ_extension n hm
  let L : ℝ →L[ℝ] A := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have hline : (g ∘ L) =ᶠ[𝓝 0] (m ∘ L) := he.comp_tendsto ht
  change iteratedDeriv n (m ∘ L) 0 = _
  rw [←hline.iteratedDeriv_eq n,iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hg _ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,map_zero,(he.iteratedFDeriv ℝ n).eq_of_nhds]
  simp [L]

/-- At the true moving minimum all directional Taylor coefficients are
diagonal evaluations of the derivatives of the same multivariate function. -/
theorem minimum_amplitude_jets [CompleteSpace A] [CompleteSpace V] [ProperSpace V]
    {u : A × V → ℝ} (hu : ContDiff ℝ ∞ u)
    (hstrict : ∀ᶠ z in 𝓝 (0 : V), z ≠ 0 → u (0,0) < u (0,z))
    (hH : (normalHessian u (0,0)).IsInvertible) :
    ∃ (φ : A → V) (r : ℝ), 0 < r ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
      (∀ᶠ v in 𝓝 0, φ v ∈ ball 0 r ∧ IsMinOn (fun z => u (v,z)) (closedBall 0 r) (φ v)) ∧
      ∀ (n : ℕ) (v : A), iteratedDeriv n (fun q : ℝ => u (q • v,φ (q • v))) 0 =
        iteratedFDeriv ℝ n (fun w => u (w,φ w)) 0 (fun _ => v) := by
  obtain ⟨φ,r,hr,hφ,hs,hm⟩ := smooth_normal_minimum hu 0 hstrict hH
  have hred : ContDiffAt ℝ ∞ (fun a => u (a,φ a)) 0 := hu.contDiffAt.comp 0 (contDiffAt_id.prodMk hs)
  exact ⟨φ,r,hr,hφ,hs,hm,fun n v => ray_derivative n (hred.of_le (WithTop.coe_le_coe.mpr (le_top (a := (n:ℕ∞))))) v⟩

end Petersen.MetricFamily
