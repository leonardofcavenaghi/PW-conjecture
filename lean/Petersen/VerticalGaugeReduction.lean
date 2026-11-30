import Petersen.VerticalGaugeChannel

/-! # The d² coefficient vanishes on the distinguished equator -/

noncomputable section
open Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background FlatCoordinates Perturbation RotationExpansion
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

/-- The first half of the d² comparison in Lemma 6.2. In any smooth family
with the displayed first tensor and second tangential correction, the exact
stationary quadratic curvature is zero. -/
theorem vertical_channel_reduced_zero {P : T} {b w : V₃} (hb : Equatorial P b) (hw : w ⬝ᵥ b = 0)
    {t : ℝ} (ht : 0<t) {G : Family} (hg : ContDiff ℝ ∞ G) (hbg : slice G 0 = tensor (metricField P b t))
    (h₁ : slice (timeD G) 0 = LocalComparison.product (killingForm P b w ht) (verticalForm P b ht))
    (h₂ : ∀ U W q : Angle,
      let p := torusPoint P b q
      let v := flat p ht (V p b)
      angularCoefficient G 0 angleInclude U W q = metric p ht (rotation p w) (rotation p w) / 4 *
        sym v v (angular p b U.1 U.2) (angular p b W.1 W.2))
    (C : Submodule ℝ E₄) (hC : IsCompl C (fixed reflectCoords)) {φ : ℝ → C × C}
    (hφ : ContDiffAt ℝ 1 φ 0) (hφ₀ : φ 0 = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ (fun z => graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL) (0,z))) 0))
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential (graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL)) (s,φ s) = 0) :
    iteratedDeriv 2 (fun s => graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL) (s,φ s)) 0 / 2 = 0 := by
  have h := rankOne_reduction hb hw ht hg hbg (verticalSlope t) (verticalForm P b ht)
    (fun U => (verticalForm_smooth P b ht U).differentiable (by simp)) (fun _ hx U => verticalForm_on_torus hb ht hx U)
    h₁ C hC hφ hφ₀ hinj hs
  have he (U W : Angle) : angularCoefficient G 0 angleInclude U W = rankOneGram P b w ht (verticalSlope t) U W :=
    funext fun q => (h₂ U W q).trans (vertical_channel_gram hb w ht q U W)
  simpa only [he,sub_self,operator,iteratedFDeriv_zero,Pi.zero_apply,ContinuousMultilinearMap.zero_apply,add_zero,zero_div,sub_zero] using h

end Petersen.GaugeComparison
