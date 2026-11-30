import Petersen.RankOneReduction

/-! # Constructing the rotation comparison for two perpendicular-axis channels -/

noncomputable section
open Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background FlatCoordinates Perturbation RotationExpansion LocalComparison
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

private theorem first_eval {L : T → V₃} (hL : ContDiff ℝ ∞ L) (P : T) (b : V₃) {t : ℝ} (ht : 0<t) (x U W : E₄) :
    let p := param P b x
    let Z := fderiv ℝ (param P b) x
    slice (timeD (angularRotation L P b t)) 0 x U W =
      (metric p ht (rotation p (fderiv ℝ L p (Z U))) (Z W) + metric p ht (Z U) (rotation p (fderiv ℝ L p (Z W))))/2 := by
  have hd := (Expression.entry U W).parameter_deriv (angularRotation_smooth hL P b ht) 0 x
  change HasDerivAt (fun s => angularRotation L P b t (s,x) U W) _ 0 at hd
  rw [show (fun s => angularRotation L P b t (s,x) U W) = _ from funext (fun s => angularRotation_apply hL _ _ ht s x U W)] at hd
  exact hd.deriv.symm.trans (pullback_coefficients (hL.differentiable (by simp) _) _ _ ht).1

theorem angularRotation_first_add {L M : T → V₃} (hL : ContDiff ℝ ∞ L) (hM : ContDiff ℝ ∞ M)
    (P : T) (b : V₃) {t : ℝ} (ht : 0<t) :
    slice (timeD (angularRotation (L+M) P b t)) 0 = slice (timeD (angularRotation L P b t)) 0 + slice (timeD (angularRotation M P b t)) 0 := by
  funext x U W
  simp only [Pi.add_apply,first_eval (L:=L+M) (hL.add hM) P b ht,first_eval hL P b ht,first_eval hM P b ht,
    fderiv_add (hL.differentiable (by simp) _) (hM.differentiable (by simp) _),ContinuousLinearMap.add_apply,
    map_add,←Cheeger.ambientForm_apply ht]; ring

private theorem vanish_add {S : Submodule ℝ E₄} {O : Set E₄} {K M : ChartTensor}
    (hK : VanishingJets S O K) (hM : VanishingJets S O M)
    (k : ∀ U W, Differentiable ℝ (fun x => K x U W)) (m : ∀ U W, Differentiable ℝ (fun x => M x U W)) :
    VanishingJets S O (K+M) where
  value x hx ht U W := by simp [hK.value x hx ht U W,hM.value x hx ht U W]
  tangent_pair x hx ht U hU W hW N := by
    simp only [direction,Pi.add_apply,fderiv_fun_add (k U W x) (m U W x),ContinuousLinearMap.add_apply]
    exact (congrArg₂ (· + ·) (hK.tangent_pair x hx ht U hU W hW N) (hM.tangent_pair x hx ht U hU W hW N)).trans (zero_add _)

/-- A genuine two-axis reference with the required first jets and the exact
prescribed longitude slope. The axes w,z need only be perpendicular to b. -/
theorem twoAxis_reference {P : T} {b w z : V₃} (hb : Equatorial P b) (hw : w ⬝ᵥ b=0) (hz : z ⬝ᵥ b=0)
    {t : ℝ} (ht : 0<t) (a c : Angle →L[ℝ] ℝ) (η ξ : LocalComparison.Form)
    (hη : ∀ U, Differentiable ℝ (fun x => η x U)) (hξ : ∀ U, Differentiable ℝ (fun x => ξ x U))
    (he : ∀ x ∈ fixed reflectCoords, ∀ U, η x U = a (readAngle U))
    (hi : ∀ x ∈ fixed reflectCoords, ∀ U, ξ x U = c (readAngle U))
    (G : Family) (hg : slice (timeD G) 0 = product (killingForm P b w ht) η + product (killingForm P b z ht) ξ) :
    let D := a.smulRight w+c.smulRight z
    ∃ L : T → V₃, ContDiff ℝ ∞ L ∧
      (∀ᶠ q in 𝓝 (0:Angle), L (torusPoint P b q) = 0+D q ∧ ∀ W : Angle,
        fderiv ℝ L (torusPoint P b q) (angular (torusPoint P b q) b W.1 W.2) = D W) ∧
      ∃ Ω : Set E₄, IsOpen Ω ∧ (0:E₄) ∈ Ω ∧ VanishingJets (fixed reflectCoords) Ω (slice (firstDifference G (angularRotation L P b t)) 0) := by
  obtain ⟨f,hf,ha,O,hO,h₀,df⟩ := angular_primitive hb a
  obtain ⟨g,hg',hc,O',hO',h₀',dg⟩ := angular_primitive hb c
  let L := axisBy f w
  let M := axisBy g z
  have hL : ContDiff ℝ ∞ L := hf.smul contDiff_const
  have hM : ContDiff ℝ ∞ M := hg'.smul contDiff_const
  refine ⟨L+M,hL.add hM,?_,O∩O',hO.inter hO',⟨h₀,h₀'⟩,?_⟩
  · filter_upwards [ha,hc] with q hq hq'
    refine ⟨by simp [L,M,axisBy,hq.1,hq'.1],?_⟩
    intro U; rw [fderiv_add (hL.differentiable (by simp) _) (hM.differentiable (by simp) _),ContinuousLinearMap.add_apply]
    dsimp only [L,M]; rw [axisBy_deriv hf,axisBy_deriv hg',hq.2 U,hq'.2 U]; rfl
  · let r (η : LocalComparison.Form) (f : T → ℝ) : LocalComparison.Form := fun x U => η x U - differentialForm P b f x U
    have hd {F : T → ℝ} (hF : ContDiff ℝ ∞ F) {θ : LocalComparison.Form} (hθ : ∀ U, Differentiable ℝ (fun x => θ x U)) (U : E₄) :
        Differentiable ℝ (fun x => r θ F x U) := (hθ U).sub ((differentialForm_smooth hF P b U).differentiable (by simp))
    have hK (e : V₃) (U : E₄) := (killingForm_smooth P b e ht U).differentiable (by simp)
    have hs {S : V₃} {F : T → ℝ} (hF : ContDiff ℝ ∞ F) {θ : LocalComparison.Form} (hθ : ∀ U, Differentiable ℝ (fun x => θ x U)) (U W : E₄) :
        Differentiable ℝ (fun x => product (killingForm P b S ht) (r θ F) x U W) := by
      simp only [product,div_eq_mul_inv]; exact (((hK S U).mul (hd hF hθ W)).add ((hK S W).mul (hd hF hθ U))).mul_const _
    have h₁ : VanishingJets (fixed reflectCoords) (O∩O') (product (killingForm P b w ht) (r η f)) :=
      product_vanishing (hK w) (hd hf hη) (fun _ _ hx _ hU => killingForm_zero hb hw ht hx hU)
        (fun x hx hxt U => sub_eq_zero.mpr ((he x hxt U).trans (df x hx.1 hxt U).symm))
    have h₂ : VanishingJets (fixed reflectCoords) (O∩O') (product (killingForm P b z ht) (r ξ g)) :=
      product_vanishing (hK z) (hd hg' hξ) (fun _ _ hx _ hU => killingForm_zero hb hz ht hx hU)
        (fun x hx hxt U => sub_eq_zero.mpr ((hi x hxt U).trans (dg x hx.2 hxt U).symm))
    have hEq : slice (firstDifference G (angularRotation (L+M) P b t)) 0 =
        product (killingForm P b w ht) (r η f) + product (killingForm P b z ht) (r ξ g) := by
      funext x U W; change slice (timeD G) 0 x U W - slice (timeD _) 0 x U W = _
      rw [hg,angularRotation_first_add hL hM P b ht,singleAxis_first hf P b w ht,singleAxis_first hg' P b z ht]
      simp only [product,Pi.add_apply,r]; ring
    rw [hEq]; exact vanish_add h₁ h₂ (hs hf hη) (hs hg' hξ)

/-- Equation (24) for the sum of two independent perpendicular Killing
axes. All first-jet comparison conditions come from their local primitives. -/
theorem twoAxis_reduction {P : T} {b w z : V₃} (hb : Equatorial P b) (hw : w ⬝ᵥ b=0) (hz : z ⬝ᵥ b=0)
    {t : ℝ} (ht : 0<t) {G : Family} (hg : ContDiff ℝ ∞ G) (hbg : slice G 0 = tensor (metricField P b t))
    (a c : Angle →L[ℝ] ℝ) (η ξ : LocalComparison.Form)
    (hη : ∀ U, Differentiable ℝ (fun x => η x U)) (hξ : ∀ U, Differentiable ℝ (fun x => ξ x U))
    (he : ∀ x ∈ fixed reflectCoords, ∀ U, η x U = a (readAngle U))
    (hi : ∀ x ∈ fixed reflectCoords, ∀ U, ξ x U = c (readAngle U))
    (h₁ : slice (timeD G) 0 = product (killingForm P b w ht) η + product (killingForm P b z ht) ξ)
    (C : Submodule ℝ E₄) (hC : IsCompl C (fixed reflectCoords)) {φ : ℝ → C × C}
    (hφ : ContDiffAt ℝ 1 φ 0) (hφ₀ : φ 0 = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ (fun z => graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL) (0,z))) 0))
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential (graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL)) (s,φ s) = 0) :
    let Δ := fun U W => angularCoefficient G 0 angleInclude U W - gramEntry (torusPoint P b) (a.smulRight w+c.smulRight z) ht U W
    iteratedDeriv 2 (fun s => graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL) (s,φ s)) 0 / 2 = operator (Δ X X) (Δ Y Y) (Δ X Y) 0 := by
  obtain ⟨L,hL,haff,Ω,hΩ,h₀,hj⟩ := twoAxis_reference hb hw hz ht a c η ξ hη hξ he hi G h₁
  exact reduced_in_angular_chart hb ht hg hbg hL haff hΩ h₀ hj C hC hφ hφ₀ hinj hs

/-- The explicit ordered mixed part of the Gram tensor. -/
theorem gramEntry_cross (P : Angle → T) {t : ℝ} (ht : 0<t) (w z : V₃) (a c : Angle →L[ℝ] ℝ) (U W q : Angle) :
    gramEntry P (a.smulRight w+c.smulRight z) ht U W q - gramEntry P (a.smulRight w) ht U W q - gramEntry P (c.smulRight z) ht U W q =
      metric (P q) ht (rotation (P q) w) (rotation (P q) z) * (a U * c W + c U * a W)/4 := by
  have he := metric_symmetric (P q) ht (rotation (P q) z) (rotation (P q) w)
  simp only [←Cheeger.ambientForm_apply ht] at he
  simp only [gramEntry,ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,map_add,map_smul,←Cheeger.ambientForm_apply ht,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,he]; ring

end Petersen.GaugeComparison
