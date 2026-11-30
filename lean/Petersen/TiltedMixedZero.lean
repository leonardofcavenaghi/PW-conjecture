import Petersen.MixedAxisZero
import Petersen.MixedNormalCorrection

/-! # The two mixed normal forcing channels have their prescribed transverse axes -/

noncomputable section
open Matrix Filter Topology Metric Set
open scoped ContDiff Matrix Manifold
namespace Petersen.MixedHalfTurn
open AngularChart AngularVariation FlatCoordinates Background Perturbation MetricFamily GaugeComparison

theorem actualMinimum_chart {P : Background.Total} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) {a : Amplitudes}
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) {G : Family} (hG : ChartRealizes hp ht a f G) :
    ∀ᶠ s in 𝓝 0, tensor (actualField ht a f s P b hp)=slice G s := by
  filter_upwards [eventually_vert_positive ht a hf,hG] with s hs hg
  rw [actualField_realized ht a f s P b hp hf hs]
  funext x U W
  exact (smoothTotal_assembled ht a f s hf hs _ _ _).trans (hg x U W).symm

theorem actualMinimum_realizes {t : ℝ} (ht : 0<t) {a : Amplitudes} {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (r : ℝ) (q v : Angle) {G : Family} (hG : ChartRealizes (equatorial q v) ht a f G) :
    actualMinimum ht a f r q v =ᶠ[𝓝 0] longitudeMinimum G r := by
  filter_upwards [actualMinimum_chart (equatorial q v) ht hf hG] with s h
  simp only [actualMinimum,longitudeMinimum,longitudeGraph_apply,h]

theorem points_dot (q v : Angle) : (points q v).1 ⬝ᵥ (points q v).2 = Real.cos (v.2-v.1) := by
  have hp : Equatorial (east q,east q) (axis q) := by simpa [points,circle] using equatorial q 0
  have hcross : (axis q ⨯₃ east q) ⬝ᵥ (axis q ⨯₃ east q)=1 := by
    rw [cross_dot_cross,hp.axis_unit,show east q ⬝ᵥ east q=1 from hp.first_unit,
      show east q ⬝ᵥ axis q=0 from hp.first_perp]; norm_num
  simp [points,circle,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,hcross,
    show east q ⬝ᵥ east q=1 from hp.first_unit,dotProduct_comm (axis q ⨯₃ east q) (east q),Real.cos_sub]

theorem points_generic (q v : Angle) (hv : genericPhase v) : ((points q v).1 ⬝ᵥ (points q v).2)^2<1 := by
  rw [points_dot]; exact (lt_of_eq_of_lt (by linarith [Real.sin_sq_add_cos_sq (v.2-v.1)] :
    Real.cos (v.2-v.1)^2 = 1-Real.sin (v.2-v.1)^2) (sub_lt_self _ (sq_pos_of_ne_zero hv)))

theorem actualMixed_zero_axis {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) {A B r : ℝ} (hr : 0<r) (q v : Angle) (hv : genericPhase v)
    (hA : A*(axis q ⬝ᵥ ex)=0) (hB : B*(axis q ⬝ᵥ ey)=0) : actualMixed ht f A B r q v=0 := by
  have h (d : ℝ) :
      iteratedDeriv 2 (actualMinimum ht ⟨A,B,0,d⟩ f r q v) 0/2=iteratedDeriv 2 (actualMinimum ht ⟨-A,-B,0,d⟩ f r q v) 0/2 := by
    obtain ⟨G,hg,hG⟩:=exists_angular_realization (equatorial q v) ht ⟨A,B,0,d⟩ hf
    obtain ⟨H,hh,hH⟩:=exists_angular_realization (equatorial q v) ht ⟨-A,-B,0,d⟩ hf
    rw [(actualMinimum_realizes ht hf r q v hG).iteratedDeriv_eq 2,(actualMinimum_realizes ht hf r q v hH).iteratedDeriv_eq 2]
    exact mixed_ab_cd_zero (equatorial q v) ht (points_generic q v hv) hA hB 0 d hf hG hH hg hh hr
  simp only [actualMixed,one_mul,neg_one_mul,h,sub_self,zero_sub,neg_add_cancel,zero_div]

/-- In the pure AD forcing the derivative in the y tilt is zero. In the pure
BD forcing the derivative in the x tilt is zero. The statement concerns
the graph infima themselves for all positive graph radii. -/
theorem forcing_transverse_zero {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (v : Angle) (hv : genericPhase v) {r : ℝ} (hr : 0<r) :
    normalForcing ht f 1 0 r (0,1) v=0 ∧ normalForcing ht f 0 1 r (1,0) v=0 := by
  have ha (u : ℝ) : actualMixed ht f 1 0 r (u • ((0,1):Angle)) v=0 := by
    apply actualMixed_zero_axis ht hf hr _ v hv <;> simp [axis,ex]
  have hb (u : ℝ) : actualMixed ht f 0 1 r (u • ((1,0):Angle)) v=0 := by
    apply actualMixed_zero_axis ht hf hr _ v hv <;> simp [axis,ey]
  simp only [normalForcing,ha,hb,deriv_const, and_self]

end Petersen.MixedHalfTurn
