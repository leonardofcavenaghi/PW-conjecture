import Petersen.MixedGaugeEstimates
import Petersen.ReflectionTensors

/-! # The odd constant-axis tensors occurring in the cd cross term -/

noncomputable section
open Matrix
open scoped Matrix
namespace Petersen.GaugeComparison
open Background Perturbation Reflection
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

private def rotationDual (p : T) {t : ℝ} (_ht : 0<t) : V₃ →ₗ[ℝ] Covector :=
  (Cheeger.ambientForm t p).toLinearMap₁₂.comp (rotation p)

private def verticalAxis (p : T) : V₃ →ₗ[ℝ] T :=
  (LinearMap.inr ℝ V₃ V₃).comp ((LinearMap.snd ℝ V₃ V₃).comp (rotation p))

private def verticalDual (p : T) {t : ℝ} (_ht : 0<t) : V₃ →ₗ[ℝ] Covector :=
  (Cheeger.ambientForm t p).toLinearMap₁₂.comp (verticalAxis p)

private theorem rotationDual_spec (p : T) {t : ℝ} (ht : 0<t) (w : V₃) :
    rotationDual p ht w = flat p ht (rotation p w) := LinearMap.ext (fun _ => Cheeger.ambientForm_apply ht _ _ _)

private theorem verticalDual_spec (p : T) {t : ℝ} (ht : 0<t) (w : V₃) :
    verticalDual p ht w = flat p ht (V p w) := LinearMap.ext (fun _ => Cheeger.ambientForm_apply ht _ _ _)

private theorem odd_product (K V : V₃ →ₗ[ℝ] Covector) (b w z : V₃) (X Y : T) :
    (sym (K w) (V z) X Y - sym (K (reflect b w)) (V (reflect b z)) X Y)/2 =
      (w ⬝ᵥ b)*sym (K b) (V (transverseAxis b z)) X Y +
      (z ⬝ᵥ b)*sym (K (transverseAxis b w)) (V b) X Y := by
  simp only [sym_apply,reflect_apply,transverseAxis,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,dotProduct_comm b w,dotProduct_comm b z]
  ring

/-- Exact odd summands of hc and hd under equatorial reflection, as full
tensors on the ambient space. This includes the term proportional to bx
times the transverse component of ez. -/
theorem cd_odd_components {b : V₃} (hb : b ⬝ᵥ b = 1) (p X Y : T) {t : ℝ} (ht : 0<t)
    (w z : V₃) :
    let K := fun p a => flat p ht (rotation p a)
    let v := fun p a => flat p ht (V p a)
    let C := fun p X Y => sym (K p z) (K p z) X Y
    let D := fun p X Y => sym (K p w) (v p z) X Y
    let R := both b
    (C p X Y - C (R p) (R X) (R Y))/2 =
      2*(z ⬝ᵥ b)*sym (K p (transverseAxis b z)) (K p b) X Y ∧
    (D p X Y - D (R p) (R X) (R Y))/2 =
      (z ⬝ᵥ b)*sym (K p (transverseAxis b w)) (v p b) X Y +
      (w ⬝ᵥ b)*sym (K p b) (v p (transverseAxis b z)) X Y := by
  have hax (a : V₃) (Z : T) := axisFlat_reflect hb p Z ht (reflect b a)
  simp only [reflect_involution hb] at hax
  have hK (a : V₃) (Z : T) := (hax a Z).1
  have hV (a : V₃) (Z : T) := (hax a Z).2.2
  have hC := odd_product (rotationDual p ht) (rotationDual p ht) b z z X Y
  have hD := odd_product (rotationDual p ht) (verticalDual p ht) b w z X Y
  simp only [rotationDual_spec,verticalDual_spec,sym_apply] at hC hD
  dsimp only
  simp only [sym_apply,hK,hV]
  constructor <;> linarith only [hC,hD]

end Petersen.GaugeComparison
