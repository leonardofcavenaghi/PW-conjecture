import Petersen.CubicInputDerivative
import Petersen.GaugeComparisonAngular

/-! # The Fourier operator for the actual independent cubic metric input -/

noncomputable section
namespace Petersen.MetricFamily
open Perturbation Manifold Filter Topology GaugeComparison CompactPlanes Background
open AngularChart FlatCoordinates AngularVariation
open scoped ContDiff Matrix

/-- Restriction of χ to the torus, in angular coordinates centered at P. -/
def chiAngles {P : Background.Total} {b : Vec} (hb : Equatorial P b)
    (f : Petersen.Total → CorrectionValues) (q : Angle) := (f (sphereParam hb (angleInclude q))).chi

/-- The actual curvature numerator in the paper's frame X,Y has first
derivative (e_z⋅b)² times the Fourier operator in the independent cubic input.
The calculation holds at every phase, including coincident sphere points. -/
theorem cubic_angular_deriv {g : ℝ × ℝ → TotalMetric} (hg : ChartsRegular g) {t : ℝ} (ht : 0<t)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (v : AmplitudeSpace) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (he : RealizesCubicPaths g ht v f) {P : Background.Total} {b : Vec} (hb : Equatorial P b) :
    let r := sphereParam hb
    let D := mfderiv 𝓘(ℝ,E₄) totalModel r 0
    HasDerivAt (fun s : ℝ => curvatureNumerator (g (0,s)) (r 0) (D (angleInclude X)) (D (angleInclude Y)))
      ((ez ⬝ᵥ b)^2 * Fourier.realCorrection t (chiAngles hb f) 0) 0 := by
  let r := sphereParam hb
  let j := angleInclude
  let χ := chiAngles hb f
  let a := (ez ⬝ᵥ b)^2
  let k (s : ℝ) := g (0,s)
  have hk : ChartsRegular k := chartsRegular_comp hg (contDiff_const.prodMk contDiff_id)
  obtain ⟨G,hG,hrep⟩ := hk r (sphereParam_smooth hb)
  have hr (s : ℝ) : slice G s=paramTensor (k s) r := hrep s
  have h₀ : slice G 0=tensor (metricField P b t) := by
    rw [hr]; funext x U V
    exact (hbg _ _ _).trans (actual_metric hb ht x U V).symm
  have hp := curvature_deriv_principal hG (angleInclude_mem X) (angleInclude_mem Y)
    (by rw [h₀]; exact (angular_regular hb ht).ne_zero)
    (fun U hU V hV W => by rw [h₀]; exact parallel_frame hb ht (fixed reflectCoords).zero_mem hU hV W)
  let E (U V q : Angle) := slice (timeD G) 0 (j q) (j U) (j V)
  have entry (U V q : Angle) : E U V q =
      third (torusPoint P b q) ht (f (r (j q)))
        (angular (torusPoint P b q) b U.1 U.2) (angular (torusPoint P b q) b V.1 V.2) := by
    let x := j q
    let D := mfderiv 𝓘(ℝ,E₄) totalModel r x
    have hd := ((Expression.entry (j U) (j V)).parameter_deriv hG 0 x).deriv
    change deriv (fun s => slice G s x (j U) (j V)) 0=E U V q at hd
    have hD (u : Angle) : Cheeger.ambientD (r x) (D (j u))=angular (torusPoint P b q) b u.1 u.2 :=
      (sphereParam_differential hb x _).trans (angular_differential hb (angleVector q) (angleVector u))
    rw [←hd]
    simp_rw [hr]
    change deriv (fun s : ℝ => (g (0,s)).inner (r x) (D (j U)) (D (j V))) 0=_
    rw [cubic_input_deriv hg ht v hf he,sphereParam_ambient,hD,hD]
    rfl
  have hvals (q : Angle) : E X X q=(a/(4*(1+2*t)^2))*χ q ∧ E Y Y q=(a/4)*χ q ∧ E X Y q=(a/(4*(1+2*t)))*χ q := by
    let Q := torusPoint P b q
    let A := sym (flat Q ht (V Q ez)) (flat Q ht (V Q ez))
    obtain ⟨hx,hy,hz⟩ := vertical_entries (equatorial_param hb (angleVector q)) ht ez ez
    change A (frameX Q b) (frameX Q b)=_ at hx
    change A (frameY Q b) (frameY Q b)=_ at hy
    change A (frameX Q b) (frameY Q b)=_ at hz
    rw [entry,entry,entry]
    change χ q*A (frameX Q b) (frameX Q b)=_ ∧ χ q*A (frameY Q b) (frameY Q b)=_ ∧ χ q*A (frameX Q b) (frameY Q b)=_
    rw [hx,hy,hz]
    simp only [a,pow_two, mul_comm (χ q),and_self]
  have hx : E X X=(a/(4*(1+2*t)^2)) • χ := funext fun q => (hvals q).1
  have hy : E Y Y=(a/4) • χ := funext fun q => (hvals q).2.1
  have hz : E X Y=(a/(4*(1+2*t))) • χ := funext fun q => (hvals q).2.2
  have hχ : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.mp
    (hf.chi.comp ((sphereParam_smooth hb).comp angleInclude.contDiff.contMDiff))
  have e := principal_on_angles (slice_smooth (timeD_smooth hG) 0) 0 j 0
  simp only [zero_add,map_zero] at e
  change principalCurvature (slice (timeD G) 0) 0 (j X) (j Y)=operator (E X X) (E Y Y) (E X Y) 0 at e
  rw [hx,hy,hz,vertical_operator ht a χ (hχ.of_le (by decide))] at e
  rw [e] at hp
  have eqn (s : ℝ) : coordinateCurvature (slice G s) 0 (j X) (j Y) =
      curvatureNumerator (g (0,s)) (r 0) (mfderiv 𝓘(ℝ,E₄) totalModel r 0 (j X)) (mfderiv 𝓘(ℝ,E₄) totalModel r 0 (j Y)) := by
    rw [hr]; exact intrinsic_in_param _ (r:=r) (sphereParam_smooth hb) _ (sphereParam_regular hb 0) _ _
  exact hp.congr_of_eventuallyEq (Eventually.of_forall fun s => (eqn s).symm)

end Petersen.MetricFamily
