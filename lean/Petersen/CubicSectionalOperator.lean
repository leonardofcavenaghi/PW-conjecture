import Petersen.CubicAngularOperator
import Petersen.FixedLatitudeArea

/-! # The cubic input on the intrinsic sectional curvature of the central plane -/

noncomputable section
namespace Petersen.FixedLatitude
open Manifold Background BackgroundCurvature Background.LatitudeSlice MetricFamily Filter Topology
open CompactPlanes AngularChart DiagonalAxes FlatCoordinates AngularVariation Perturbation Antipodal
open scoped ContDiff Matrix

/-- The central fixed-base and moving-latitude frames give the same
sectional curvature, for every metric and at every phase. -/
theorem sectional_fixed_origin {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (S : Orthogonal) (g : TotalMetric) :
    sectional g (plane S h 0) = sliceSectional ht g (originAxes.rotation.trans S) h 0 := by
  obtain ⟨d,k,_,hd,_,hk,hcoords⟩ := coordinates ht h S
  have h₀ := hcoords.self_of_nhds
  rw [hd,hk] at h₀
  obtain ⟨F,hp,hb,_,_,he⟩ := h₀
  have hF : F=originAxes := by
    cases F with
    | mk p b _ _ _ =>
      change p=![1,0,0] at hp
      change b=north at hb
      subst p; subst b; rfl
  subst F
  exact he g

/-- Dividing the true curvature numerator by the area of its frame multiplies
the cubic input by 1+2t. This also holds at coincident or antipodal points. -/
theorem cubic_sectional_deriv {g : ℝ × ℝ → TotalMetric} (hg : ChartsRegular g) {t : ℝ} (ht : 0<t)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (v : AmplitudeSpace) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (he : RealizesCubicPaths g ht v f) (F : Background.LatitudeSlice.Axes) {c s : ℝ} (h : c^2+s^2=1) :
    let hb := rotated_equatorial F (center_equatorial h)
    HasDerivAt (fun r : ℝ => sliceSectional ht (g (0,r)) (originAxes.rotation.trans F.rotation) h 0)
      ((1+2*t)*(ez ⬝ᵥ F.linear ez)^2*Fourier.realCorrection t (chiAngles hb f) 0) 0 := by
  let hb := rotated_equatorial F (center_equatorial h)
  let ρ := sphereParam hb
  let D := mfderiv 𝓘(ℝ,E₄) totalModel ρ 0
  let k := fun r : ℝ => g (0,r)
  let A := fun r : ℝ => fixedArea k F.rotation h (r,0)
  let K := fun r : ℝ => fixedSec k F.rotation h (r,0)
  let C := fun r : ℝ => curvatureNumerator (k r) (ρ 0) (D (angleInclude AngularVariation.X)) (D (angleInclude AngularVariation.Y))
  have hC := cubic_angular_deriv hg ht hbg v hf he hb
  have hreg : ChartsRegular k := chartsRegular_comp hg (contDiff_const.prodMk contDiff_id)
  have hA : ContDiff ℝ ∞ A := (fixed_smooth hreg F.rotation h).1.comp (contDiff_id.prodMk contDiff_const)
  have hK : ContDiff ℝ ∞ K := (fixed_smooth hreg F.rotation h).2.comp (contDiff_id.prodMk contDiff_const)
  have hA₀ : A 0=1/(1+2*t) := fixedArea_origin ht h F.rotation hbg
  have hK₀ : K 0=0 := by
    change sectional (g 0) (plane F.rotation h 0)=0
    rw [sectional_fixed_origin ht,sectional_background ht hbg,timeSec_eq,intrinsicTimeSlice_zero,zero_div]
  have e (r : ℝ) : C r=A r*K r := by
    change curvatureNumerator (k r) (ρ 0) (D _) (D _)=_
    apply (intrinsic_in_param (k r) (r:=ρ) (sphereParam_smooth hb) 0 (sphereParam_regular hb 0) _ _).symm.trans
    have e := angularGraph_eq_area_sectional h F (k r) 0
    rw [map_zero] at e
    exact e
  let B := (ez ⬝ᵥ F.linear ez)^2*Fourier.realCorrection t (chiAngles hb f) 0
  have heq : deriv C 0=B := hC.deriv
  rw [show C=A*K from funext e,deriv_mul (hA.differentiable (by simp) 0) (hK.differentiable (by simp) 0),hA₀,hK₀,mul_zero,zero_add] at heq
  have hn : 1+2*t≠0 := by positivity
  have hval : deriv K 0=(1+2*t)*(ez ⬝ᵥ F.linear ez)^2*Fourier.realCorrection t (chiAngles hb f) 0 := by
    dsimp only [B] at heq
    field_simp [hn] at heq
    linarith only [heq]
  dsimp only
  rw [←hval]
  exact (hK.differentiable (by simp) 0).hasDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun r => (sectional_fixed_origin ht h F.rotation (k r)).symm)

end Petersen.FixedLatitude
