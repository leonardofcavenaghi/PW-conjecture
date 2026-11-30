import Petersen.AngularLatitudeMinimum
import Petersen.PhysicalFlagJets

/-! # A quadratic normal bound forces criticality of the reduced quadratic on the equator -/

noncomputable section
open Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.FixedLatitude
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily CompactPlanes

/-- The squared equatorial tilt of the second moving axis. In a frame whose
normal is the north pole this is the squared transverse normal coordinate. -/
def tiltSq (k : SliceFlags) : ℝ := (k.2.1 0)^2+(k.2.1 1)^2

private theorem tiltSq_center (a b : ℝ) : tiltSq (centralFlag a b)=0 := by
  norm_num [tiltSq,centralFlag,north]

private theorem tiltSq_center_derivative (a b : ℝ) : HasFDerivAt (𝕜:=ℝ) tiltSq 0 (centralFlag a b) := by
  let k := centralFlag a b
  let u := fun k : SliceFlags => k.2.1 0
  let w := fun k : SliceFlags => k.2.1 1
  have hu : DifferentiableAt ℝ u k := by dsimp [u]; fun_prop
  have hw : DifferentiableAt ℝ w k := by dsimp [w]; fun_prop
  have h₁ : u k=0 := by norm_num [u,k,centralFlag,north]
  have h₂ : w k=0 := by norm_num [w,k,centralFlag,north]
  simpa only [h₁,h₂,zero_pow (by decide : (2:ℕ)-1≠0),smul_zero,mul_zero,zero_smul,add_zero] using
    (hu.hasFDerivAt.pow 2).add (hw.hasFDerivAt.pow 2)

/-- A two-sided bound by the squared tilt is sufficient. It allows the
reduced coefficient to have either sign off the equator. -/
theorem criticalOnFlags_of_tiltSq {a b C : ℝ} (hc : a^2+b^2=1)
    {Q : SliceFlags → ℝ} (hbound : ∀ᶠ k in 𝓝 (centralFlag a b), k∈validFlags → |Q k|≤C*tiltSq k) :
    Q (centralFlag a b)=0 ∧ CriticalOnFlags Q (centralFlag a b) := by
  let k := centralFlag a b
  have h₀ : Q k=0 := by
    have h := hbound.self_of_nhds ⟨originAxes,rfl,rfl,hc⟩
    rw [tiltSq_center,mul_zero] at h
    exact abs_nonpos_iff.mp h
  refine ⟨h₀,?_⟩
  intro φ hφ hφ₀ hvalid
  let W := fun z : Normal => Q (φ z)/2
  by_cases hd : DifferentiableAt ℝ W 0
  · have ht : Tendsto φ (𝓝 0) (𝓝 k) := by simpa only [hφ₀,k] using hφ.continuousAt.tendsto
    let R := fun z : Normal => C*tiltSq (φ z)/2
    have hR : HasFDerivAt (𝕜:=ℝ) R 0 0 := by
      have h := ((hφ₀.symm ▸ tiltSq_center_derivative a b).comp 0 (hφ.differentiableAt (by simp)).hasFDerivAt).const_mul C
      simpa only [R,Function.comp_def,div_eq_mul_inv,ContinuousLinearMap.zero_comp,smul_zero,zero_smul] using h.mul_const (2:ℝ)⁻¹
    have hm : IsLocalMin (R-W) 0 := by
      filter_upwards [ht.eventually hbound,hvalid] with z hz hv
      change C*tiltSq (φ 0)/2-Q (φ 0)/2 ≤ C*tiltSq (φ z)/2-Q (φ z)/2
      rw [hφ₀,show Q (centralFlag a b)=0 from h₀,tiltSq_center]
      linarith [(le_abs_self (Q (φ z))).trans (hz hv)]
    have hzero := hm.fderiv_eq_zero
    rw [fderiv_sub hR.differentiableAt hd,hR.fderiv,zero_sub,neg_eq_zero] at hzero
    exact hzero
  · exact fderiv_zero_of_not_differentiableAt hd

end Petersen.FixedLatitude
