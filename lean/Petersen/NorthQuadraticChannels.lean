import Petersen.TiltedQuadraticExpansion
import Petersen.MixedForcingCancellation
import Petersen.CDPhysicalContact

/-! # Values and tilt derivatives of the quadratic channels on the north-axis torus -/

noncomputable section
namespace Petersen.MixedHalfTurn
open Background Perturbation MetricFamily CompactPlanes AngularVariation AngularChart GaugeComparison Filter Topology
open scoped ContDiff Matrix Manifold
set_option maxHeartbeats 1500000

theorem crossAC_north {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (A B : ℝ) (z : Angle) : crossAC ht hf A B 0 z=0 := by
  have H (a : AmplitudeSpace) : Continuous (fun v => tiltedQuadratic ht a hf 0 v) :=
    ((tiltedQuadratic_smooth ht a hf).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hcontinu : Continuous (fun v => crossAC ht hf A B 0 v) := ((H _).sub (H _)).div_const _
  apply dense_genericPhase.induction (P:=fun v => crossAC ht hf A B 0 v=0) _ (isClosed_eq hcontinu continuous_const) z
  intro v hv
  let hp := equatorial 0 v
  obtain ⟨G,hG,hg⟩ := exists_angular_realization hp ht ⟨A,B,1,0⟩ hf
  obtain ⟨J,hJ,hj⟩ := exists_angular_realization hp ht ⟨-A,-B,1,0⟩ hf
  have hab := mixed_ab_cd_zero hp ht (points_generic 0 v hv) (A:=A) (B:=B)
    (by simp [ez,ex]) (by simp [ez,ey]) 1 0 hf hg hj hG hJ (r:=1) zero_lt_one
  unfold crossAC
  rw [tiltedQuadratic_actual ht _ hf _ _ hv (r:=1) zero_lt_one,tiltedQuadratic_actual ht _ hf _ _ hv (r:=1) zero_lt_one]
  change (iteratedDeriv 2 (actualMinimum ht ⟨A,B,1,0⟩ f 1 0 v) 0/2-
    iteratedDeriv 2 (actualMinimum ht ⟨-A,-B,1,0⟩ f 1 0 v) 0/2)/2=0
  rw [(actualMinimum_realizes ht hf 1 0 v hg).iteratedDeriv_eq 2,(actualMinimum_realizes ht hf 1 0 v hj).iteratedDeriv_eq 2,hab,sub_self,zero_div]

/-- The polarized A,d and B,d terms add linearly also for the true minimum. -/
theorem physicalMixed_add_axes {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (A B : ℝ) (q z : Angle) :
    physicalMixed ht hf A B (q,z)=physicalMixed ht hf A 0 (q,z)+physicalMixed ht hf 0 B (q,z) := by
  obtain ⟨T,hT⟩ := tilted_bilinear ht hf hχ q z
  let U : AmplitudeSpace := ![A,0,0,0]
  let V : AmplitudeSpace := ![0,B,0,0]
  let W : AmplitudeSpace := ![0,0,0,1]
  have h (x y : ℝ) : physicalMixed ht hf (x*A) (y*B) (q,z)=
      (T (x • U+y • V) W + T W (x • U+y • V))/2 := by
    let K (a b : ℝ) := tiltedQuadratic ht ![a*(x*A),a*(y*B),0,b] hf q z
    have H (a b : ℝ) : K a b=T (a • (x • U+y • V)+b • W) (a • (x • U+y • V)+b • W) := by
      have e : ![a*(x*A),a*(y*B),0,b]=a • (x • U+y • V)+b • W := by
        ext i; fin_cases i <;> simp [U,V,W,Matrix.cons_val_two,Matrix.cons_val_three]
      exact (hT _).trans (congrArg (fun v => T v v) e)
    change (K 1 1-K (-1) 1-K 1 (-1)+K (-1) (-1))/8=_
    simp only [H,map_add,map_smul,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
    ring
  have e := h 1 1
  have e₁ := h 1 0
  have e₂ := h 0 1
  simp only [one_mul,zero_mul,one_smul,zero_smul,zero_add,add_zero,map_add,LinearMap.add_apply] at e e₁ e₂
  linarith only [e,e₁,e₂]

end Petersen.MixedHalfTurn
