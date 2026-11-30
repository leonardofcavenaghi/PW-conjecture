import Petersen.TiltedMixedZero
import Petersen.PhysicalTorusJets
import Petersen.AngularLatitudeMinimum

/-! # The exact physical sectional coefficient in the two tilt and two phase variables -/

noncomputable section
open Matrix Filter Topology
open scoped Matrix ContDiff Manifold
namespace Petersen.MixedHalfTurn
open Background AngularChart AngularVariation Perturbation GaugeComparison MetricFamily CompactPlanes FixedLatitude
open Real (cos sin)
local notation "Frame" => Background.LatitudeSlice.Axes
local notation "P₀" => Certificate.CheegerCurvature.center

def tiltedAxes (q v : Angle) : Frame :=
  let hp:=equatorial q v
  ⟨(points q v).1,axis q,hp.first_unit,hp.axis_unit,hp.first_perp⟩

theorem tiltedAxes_point (q v : Angle) : DiagonalAxes.move (tiltedAxes q v).linear (P₀ (cos (v.2-v.1)) (sin (v.2-v.1)))=points q v := by
  let F:=tiltedAxes q v
  let b:=axis q
  let e:=east q
  have hp : Equatorial (e,e) b := by simpa [e,b,points,circle] using equatorial q 0
  have he : b ⨯₃ (b ⨯₃ e)= -e := by
    simp [cross_cross_eq_smul_sub_smul',hp.axis_unit,show b ⬝ᵥ e=0 from (dotProduct_comm b e).trans hp.first_perp]
  apply Prod.ext
  · exact F.linear_p
  · change F.linear ![cos (v.2-v.1),sin (v.2-v.1),0] = circle e b v.2
    have hx : F.p=circle e b v.1 := rfl
    have hy : F.a=b ⨯₃ circle e b v.1 := rfl
    change cos (v.2-v.1) • F.p+sin (v.2-v.1) • F.a+(0:ℝ) • F.b=_
    rw [hx,hy,zero_smul,add_zero]
    unfold circle
    simp only [map_add,map_smul,he,smul_add,smul_smul,smul_neg,Real.cos_sub,Real.sin_sub]
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    linear_combination (cos v.2*e i+sin v.2*(b ⨯₃ e) i)*Real.sin_sq_add_cos_sq v.1

/-- Canonical smooth reduced sectional jet pulled back to the full plane-tilt and
two-longitude coordinates. The factor converts its frame area to the numerator. -/
def tiltedQuadratic {t : ℝ} (ht : 0<t) (a : AmplitudeSpace) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (q v : Angle) : ℝ :=
  1/(1+2*t)*flagJet ht a hf (tiltedAxes q v).rotation (Real.cos_sq_add_sin_sq (v.2-v.1)) 2/2

theorem tiltedQuadratic_actual {t : ℝ} (ht : 0<t) (a : AmplitudeSpace) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (q v : Angle) (hv : genericPhase v) {r : ℝ} (hr : 0<r) :
    tiltedQuadratic ht a hf q v=iteratedDeriv 2 (actualMinimum ht (amplitudes a) f r q v) 0/2 := by
  let F:=tiltedAxes q v
  let h:=Real.cos_sq_add_sin_sq (v.2-v.1)
  let hp:=DiagonalAxes.rotated_equatorial F (DiagonalAxes.center_equatorial h)
  obtain ⟨g,_,_,he,hbg,hg⟩:=smooth_deformation ht (amplitudes a) hf
  let M:=sectionalMinimum ht hg hbg F.rotation h
  obtain ⟨G,hs,hchart⟩:=hg (sphereParam hp) (sphereParam_smooth hp)
  have hreal : ChartRealizes hp ht (amplitudes a) f G := by
    filter_upwards [he] with s h' x U W
    exact (congrFun (congrFun (congrFun (hchart s) x) U) W).trans (h' _ _ _)
  have hpoint : DiagonalAxes.move F.linear (P₀ (cos (v.2-v.1)) (sin (v.2-v.1)))=points q v:=tiltedAxes_point q v
  have haxis : F.linear ez=axis q := F.linear_b
  have hreal' : ChartRealizes (equatorial q v) ht (amplitudes a) f G := by simpa only [hpoint,haxis] using hreal
  rw [(actualMinimum_realizes ht hf r q v hreal').iteratedDeriv_eq 2]
  have hjet := (corrected_angular_minimum_jets ht h hv F (amplitudes a) hf hg M he hs (.of_forall hchart) hr).1
  rw [hjet]
  exact congrArg (fun z=>1/(1+2*t)*z/2) (flagJet_eq ht a hf F.rotation h he M 2)

end Petersen.MixedHalfTurn
