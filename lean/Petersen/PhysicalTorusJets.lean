import Petersen.TimedPhaseProfile
import Petersen.SectionalMinimumOverlap
import Petersen.SectionalMinimumGerm
import Petersen.HorizontalAxisRotation
import Petersen.TorusFourierCoefficients

/-! # The actual reduced sectional curvature jets on the physical equatorial torus -/

noncomputable section
open Filter Topology Matrix Real
open scoped ContDiff Matrix
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily HorizontalAxis

/-- The same reduced jet is obtained from every global realization of the
prescribed metric near deformation parameter zero. -/
def flagJet {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (S : Orthogonal) {c s : ℝ} (h : c^2+s^2=1) (n : ℕ) : ℝ :=
  let exists_family := smooth_deformation ht (amplitudes v) hf
  let g := exists_family.choose
  let H := exists_family.choose_spec.choose_spec
  partialTime n (sectionalMinimum ht H.2.2.2 H.2.2.1 S h).value (0,centralFlag c s)

theorem flagJet_eq {t c s : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (S : Orthogonal) (h : c^2+s^2=1) {g : ℝ → TotalMetric}
    (he : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y=assembled ht (amplitudes v) f q p X Y)
    (M : SectionalMinimum ht g S c s) (n : ℕ) :
    flagJet ht v hf S h n=partialTime n M.value (0,centralFlag c s) := by
  let H := (smooth_deformation ht (amplitudes v) hf).choose_spec.choose_spec
  let K := sectionalMinimum ht H.2.2.2 H.2.2.1 S h
  have hG := K.central_germ h M (by filter_upwards [H.2.1,he] with q h₁ h₂ p X Y; exact (h₁ p X Y).trans (h₂ p X Y).symm)
  exact hG.iteratedDeriv_eq n

/-- The physical longitudes are theta-one and theta-two. The first rotates
the frame, and their difference gives its relative equatorial phase. -/
def torusJet {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (n : ℕ) (θ : ℝ × ℝ) :=
  flagJet ht v hf (longitude θ.1) (cos_sq_add_sin_sq (θ.2-θ.1)) n

private theorem longitudeAxes_ext {p q : Axes} (hp : p.p=q.p) (hb : p.b=q.b) : p=q := by
  cases p; cases q; simp_all

theorem longitude_trans (α β : ℝ) : (longitude α).trans (longitude β)=longitude (β+α) := by
  rw [←composeAxes_rotation]
  apply congrArg Axes.rotation
  apply longitudeAxes_ext
  · change (longitudeAxes β).linear ![cos α,sin α,0]=![cos (β+α),sin (β+α),0]
    rw [←(longitudeAxes β).ambient_rotation,rotate_apply]
    simp [cos_add,sin_add]
  · change (longitudeAxes β).linear Perturbation.ez=Perturbation.ez
    exact ((longitudeAxes β).ambient_rotation _).symm.trans (rotate_ez β)

private theorem longitude_period (θ : ℝ) : longitude (θ+2*π)=longitude θ := by
  apply congrArg Axes.rotation
  apply longitudeAxes_ext
  · simp [longitudeAxes]
  · rfl

theorem torusJet_periodic {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (n : ℕ) :
    (∀ z, Function.Periodic (fun x => torusJet ht v hf n (x,z)) (2*π)) ∧
    (∀ x, Function.Periodic (fun z => torusJet ht v hf n (x,z)) (2*π)) := by
  constructor <;> intro a b
  · unfold torusJet
    simp only [longitude_period,show a-(b+2*π)=a-b-2*π by ring,cos_sub_two_pi,sin_sub_two_pi]
  · unfold torusJet
    simp only [show b+2*π-a=b-a+2*π by ring,cos_add_two_pi,sin_add_two_pi]

end Petersen.CompactPlanes
