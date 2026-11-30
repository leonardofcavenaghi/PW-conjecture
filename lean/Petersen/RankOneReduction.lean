import Petersen.AngularPrimitives

/-! # The reduced quadratic coefficient for a perpendicular rank-one channel -/

noncomputable section
open Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background FlatCoordinates Perturbation RotationExpansion
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

/-- The genuine quadratic Gram correction in the perpendicular one-axis
case, expressed on the two longitude variables. -/
def rankOneGram (P : T) (b w : V₃) {t : ℝ} (ht : 0<t) (a : Angle →L[ℝ] ℝ) (U W q : Angle) : ℝ :=
  let p := torusPoint P b q
  metric p ht (rotation p w) (rotation p w) * (a U * a W) / 4

theorem rankOneGram_eq (P : T) (b w : V₃) {t : ℝ} (ht : 0<t) (a : Angle →L[ℝ] ℝ) (U W q : Angle) :
    gramEntry (torusPoint P b) (a.smulRight w) ht U W q = rankOneGram P b w ht a U W q := by
  simp only [gramEntry,rankOneGram,ContinuousLinearMap.smulRight_apply,map_smul,←Cheeger.ambientForm_apply ht,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

/-- For a genuine smooth metric family, the second reduced coefficient is
the angular curvature operator applied to the second metric coefficient
less the perpendicular-axis Gram correction. The parallel covector and
zero normal component are encoded by its full restriction on the torus. -/
theorem rankOne_reduction {P : T} {b w : V₃} (hb : Equatorial P b) (hw : w ⬝ᵥ b = 0)
    {t : ℝ} (ht : 0<t) {G : Family} (hg : ContDiff ℝ ∞ G) (hbg : slice G 0 = tensor (metricField P b t))
    (a : Angle →L[ℝ] ℝ) (η : E₄ → E₄ → ℝ) (hη : ∀ U, Differentiable ℝ (fun x => η x U))
    (hηT : ∀ x ∈ fixed reflectCoords, ∀ U, η x U = a (readAngle U))
    (h₁ : slice (timeD G) 0 = LocalComparison.product (killingForm P b w ht) η)
    (C : Submodule ℝ E₄) (hC : IsCompl C (fixed reflectCoords)) {φ : ℝ → C × C}
    (hφ : ContDiffAt ℝ 1 φ 0) (hφ₀ : φ 0 = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ (fun z => graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL) (0,z))) 0))
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential (graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL)) (s,φ s) = 0) :
    let Δ := fun U W => angularCoefficient G 0 angleInclude U W - rankOneGram P b w ht a U W
    iteratedDeriv 2 (fun s => graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL) (s,φ s)) 0 / 2 = operator (Δ X X) (Δ Y Y) (Δ X Y) 0 := by
  obtain ⟨f,hf,ha,Ω,hΩ,h₀,hd⟩ := angular_primitive hb a
  let L := axisBy f w
  have hL : ContDiff ℝ ∞ L := hf.smul contDiff_const
  have hj := singleAxis_vanishing hb hw ht hf hη h₁
    (Ω:=Ω) (fun x hx hxt U => (hηT x hxt U).trans (hd x hx hxt U).symm)
  have haff : ∀ᶠ q in 𝓝 (0:Angle), L (torusPoint P b q) = 0+(a.smulRight w) q ∧
      ∀ W : Angle, fderiv ℝ L (torusPoint P b q) (angular (torusPoint P b q) b W.1 W.2) = (a.smulRight w) W := by
    filter_upwards [ha] with q hq
    exact ⟨by simp [L,axisBy,hq.1],fun W => by rw [show fderiv ℝ L _ _ = _ from axisBy_deriv hf w _ _, hq.2 W]; rfl⟩
  simpa only [funext (rankOneGram_eq P b w ht a _ _)] using
    reduced_in_angular_chart hb ht hg hbg hL haff hΩ h₀ hj C hC hφ hφ₀ hinj hs

end Petersen.GaugeComparison
