import Petersen.AngularGaugeReduction

/-! # The first-order gauge comparison for a single perpendicular Killing axis -/

noncomputable section
open Manifold Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background FlatCoordinates Perturbation RotationExpansion
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

/-- Metric dual of a constant rotation axis, in the angular chart. -/
def killingForm (P : T) (b w : V₃) {t : ℝ} (ht : 0<t) (x U : E₄) :=
  flat (param P b x) ht (rotation (param P b x) w) (fderiv ℝ (param P b) x U)

theorem killingForm_smooth (P : T) (b w : V₃) {t : ℝ} (ht : 0<t) (U : E₄) :
    ContDiff ℝ ∞ (fun x => killingForm P b w ht x U) := by
  let p := param P b
  have hp := param_smooth P b
  have hK := (Cheeger.rotationL.contDiff.comp hp).clm_apply (contDiff_const (c:=w))
  have hu := (hp.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c:=U))
  have h := (((contMDiff_iff_contDiff.mp (Cheeger.ambientForm_smooth ht)).comp hp).clm_apply hK).clm_apply hu
  convert h using 1
  funext x
  exact (Cheeger.ambientForm_apply ht _ _ _).symm

theorem killingForm_zero {P : T} {b w : V₃} (hb : Equatorial P b) (hw : w ⬝ᵥ b = 0) {t : ℝ} (ht : 0<t)
    {x U : E₄} (hx : x ∈ fixed reflectCoords) (hU : U ∈ fixed reflectCoords) :
    killingForm P b w ht x U = 0 := by
  obtain ⟨z,v⟩ := x; obtain rfl : v = 0 := (fixed_iff _).1 hx
  obtain ⟨a,c⟩ := U; obtain rfl : c = 0 := (fixed_iff _).1 hU
  simp [killingForm,angular_differential hb,rotation_flat_angular (equatorial_param hb z) ht,hw]

def axisBy (f : T → ℝ) (w : V₃) (y : T) := f y • w

theorem axisBy_deriv {f : T → ℝ} (hf : ContDiff ℝ ∞ f) (w : V₃) (p v : T) :
    fderiv ℝ (axisBy f w) p v = (fderiv ℝ f p v) • w := by
  exact congrArg (fun A : T →L[ℝ] V₃ => A v) (((hf.differentiable (by simp) p).hasFDerivAt.smul_const w).fderiv)

def differentialForm (P : T) (b : V₃) (f : T → ℝ) (x U : E₄) :=
  fderiv ℝ f (param P b x) (fderiv ℝ (param P b) x U)

theorem differentialForm_smooth {f : T → ℝ} (hf : ContDiff ℝ ∞ f) (P : T) (b : V₃) (U : E₄) :
    ContDiff ℝ ∞ (fun x => differentialForm P b f x U) := by
  exact ((hf.fderiv_right (m:=∞) (by simp)).comp (param_smooth P b)).clm_apply
    (((param_smooth P b).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const)

theorem singleAxis_first {f : T → ℝ} (hf : ContDiff ℝ ∞ f) (P : T) (b w : V₃) {t : ℝ} (ht : 0<t) :
    slice (timeD (angularRotation (axisBy f w) P b t)) 0 =
      LocalComparison.product (killingForm P b w ht) (differentialForm P b f) := by
  funext x U W
  have hL : ContDiff ℝ ∞ (axisBy f w) := hf.smul contDiff_const
  have hd := (Expression.entry U W).parameter_deriv (angularRotation_smooth hL P b ht) 0 x
  change HasDerivAt (fun s => angularRotation (axisBy f w) P b t (s,x) U W) _ 0 at hd
  rw [show (fun s => angularRotation (axisBy f w) P b t (s,x) U W) = _ from
    funext (fun s => angularRotation_apply hL _ _ ht s x U W)] at hd
  simp only [Expression.spatial] at hd
  rw [← hd.deriv]
  rw [(pullback_coefficients (hL.differentiable (by simp) _) _ _ ht).1]
  let y := param P b x
  let Z := fderiv ℝ (param P b) x
  have hs (a : ℝ) (u v : T) : metric y ht (a • u) v = a * metric y ht u v := by
    simp only [←Cheeger.ambientForm_apply ht,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  simp only [axisBy_deriv hf,map_smul,LocalComparison.product,killingForm,differentialForm]
  rw [metric_symmetric _ ht (Z U)]
  change (metric y ht (_ • rotation y w) (Z W) + metric y ht (_ • rotation y w) (Z U))/2 = _
  rw [hs,hs]; change _ = (metric y ht _ (Z U)*_+metric y ht _ (Z W)*_)/2
  ring

/-- Equality of every metric component and of the normal first spatial jets
on tangent pairs follows from an actual perpendicular one-axis rotation. -/
theorem singleAxis_vanishing {P : T} {b w : V₃} (hb : Equatorial P b) (hw : w ⬝ᵥ b = 0)
    {t : ℝ} (ht : 0<t) {G : Family} {η : E₄ → E₄ → ℝ} {f : T → ℝ} (hf : ContDiff ℝ ∞ f)
    (hη : ∀ U, Differentiable ℝ (fun y => η y U))
    (h₁ : slice (timeD G) 0 = LocalComparison.product (killingForm P b w ht) η)
    {Ω : Set E₄} (hmatch : ∀ x ∈ Ω, x ∈ fixed reflectCoords → ∀ U, η x U = differentialForm P b f x U) :
    LocalComparison.VanishingJets (fixed reflectCoords) Ω (slice (firstDifference G (angularRotation (axisBy f w) P b t)) 0) := by
  let df := differentialForm P b f
  have he : slice (firstDifference G (angularRotation (axisBy f w) P b t)) 0 =
      LocalComparison.product (killingForm P b w ht) (fun x u => η x u - df x u) := by
    funext x u v
    change slice (timeD G) 0 x u v - slice (timeD _) 0 x u v = _
    rw [h₁,singleAxis_first hf _ _ _ ht]
    simp only [LocalComparison.product,df]; ring
  rw [he]
  exact LocalComparison.product_vanishing
    (fun U => (killingForm_smooth _ _ _ ht U).differentiable (by simp))
    (fun U => (hη U).sub ((differentialForm_smooth hf P b U).differentiable (by simp)))
    (fun _ _ hx _ hU => killingForm_zero hb hw ht hx hU)
    (fun x hx hxt U => sub_eq_zero.mpr (hmatch x hx hxt U))

end Petersen.GaugeComparison
