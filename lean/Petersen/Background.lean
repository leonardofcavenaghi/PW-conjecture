import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise Cheeger metric on the product of unit spheres

In ambient Cartesian coordinates the round metric identifies tangent vectors
and covectors. Tangency at a unit vector `p` is the equation `p ⬝ᵥ x = 0`.
We extend the operators to the ambient product and prove they preserve the
two tangent spaces. Normalizations agree with equations (1) and (2).
-/

noncomputable section
namespace Petersen.Background

open Matrix
open scoped Matrix

abbrev Vec := Fin 3 → ℝ
abbrev Total := Vec × Vec

def round (x y : Total) := x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2

def tangent (p x : Total) : Prop := p.1 ⬝ᵥ x.1 = 0 ∧ p.2 ⬝ᵥ x.2 = 0

/-- Momentum map for the diagonal rotation action. -/
def momentum (p : Total) : Total →ₗ[ℝ] Vec :=
  (crossProduct p.1).coprod (crossProduct p.2)

/-- The infinitesimal diagonal rotation with axis `w`. -/
def rotation (p : Total) : Vec →ₗ[ℝ] Total :=
  (crossProduct.flip p.1).prod (crossProduct.flip p.2)

theorem adjoint (p x : Total) (w : Vec) : round x (rotation p w) = momentum p x ⬝ᵥ w := by
  change x.1 ⬝ᵥ w ⨯₃ p.1 + x.2 ⬝ᵥ w ⨯₃ p.2 = (p.1 ⨯₃ x.1 + p.2 ⨯₃ x.2) ⬝ᵥ w
  rw [add_dotProduct, triple_product_permutation x.1, triple_product_permutation x.2,
    dotProduct_comm w, dotProduct_comm w]

theorem round_comm (x y : Total) : round x y = round y x := by
  simp only [round, dotProduct_comm x.1 y.1, dotProduct_comm x.2 y.2]

private theorem dot_nonneg (x : Vec) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem round_nonneg (x : Total) : 0 ≤ round x x :=
  add_nonneg (dot_nonneg _) (dot_nonneg _)

private theorem round_pos (x : Total) (hx : x ≠ 0) : 0 < round x x := by
  apply lt_of_le_of_ne (round_nonneg _) 
  intro h
  have h₁ : x.1 ⬝ᵥ x.1 = 0 := by linarith [round_nonneg x, dot_nonneg x.1, dot_nonneg x.2,
    show x.1 ⬝ᵥ x.1 + x.2 ⬝ᵥ x.2 = 0 from h.symm]
  have h₂ : x.2 ⬝ᵥ x.2 = 0 := by simpa [round, h₁] using h.symm
  exact hx (Prod.ext (dotProduct_self_eq_zero.mp h₁) (dotProduct_self_eq_zero.mp h₂))

/-- Half of the cometric (2) as an endomorphism under the round identification. -/
def cometricHalf (p : Total) (t : ℝ) : Total →ₗ[ℝ] Total :=
  LinearMap.id + t • (rotation p).comp (momentum p)

theorem cometric_pair (p : Total) (t : ℝ) (x y : Total) :
    round x (cometricHalf p t y) = round x y + t * (momentum p x ⬝ᵥ momentum p y) := by
  rw [← adjoint]
  change x.1 ⬝ᵥ (y.1 + t • _) + x.2 ⬝ᵥ (y.2 + t • _) = _
  simp only [round, LinearMap.comp_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

private theorem cometric_injective (p : Total) {t : ℝ} (ht : 0 < t) :
    Function.Injective (cometricHalf p t) := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro x hx
  by_contra hn
  have h := cometric_pair p t x x
  rw [hx] at h
  simp only [round, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, add_zero] at h
  linarith [show 0 < x.1 ⬝ᵥ x.1 + x.2 ⬝ᵥ x.2 from round_pos x hn,
    mul_nonneg ht.le (dot_nonneg (momentum p x))]

def cometricEquiv (p : Total) {t : ℝ} (ht : 0 < t) : Total ≃ₗ[ℝ] Total :=
  LinearEquiv.ofInjectiveEndo (cometricHalf p t) (cometric_injective p ht)

theorem cometricEquiv_apply (p : Total) {t : ℝ} (ht : 0 < t) (x : Total) :
    cometricEquiv p ht x = cometricHalf p t x := rfl

/-- The metric, including the factor of one half in equation (1). -/
def metric (p : Total) {t : ℝ} (ht : 0 < t) (x y : Total) :=
  round ((cometricEquiv p ht).symm x) y / 2

theorem metric_pair_sharp (p : Total) {t : ℝ} (ht : 0 < t) (x y : Total) :
    metric p ht ((2 : ℝ) • cometricHalf p t x) y = round x y := by
  change round ((cometricEquiv p ht).symm ((2 : ℝ) • cometricEquiv p ht x)) y / 2 = _
  rw [map_smul, LinearEquiv.symm_apply_apply]
  simp [round, smul_dotProduct]
  ring

theorem metric_positive (p : Total) {t : ℝ} (ht : 0 < t) (x : Total) (hx : x ≠ 0) :
    0 < metric p ht x x := by
  obtain ⟨u, rfl⟩ := (cometricEquiv p ht).surjective x
  have hu : u ≠ 0 := fun h => hx (by simp [h])
  unfold metric
  rw [LinearEquiv.symm_apply_apply, cometricEquiv_apply, cometric_pair]
  exact div_pos (add_pos_of_pos_of_nonneg (round_pos _ hu)
    (mul_nonneg ht.le (dot_nonneg _))) (by norm_num)

theorem metric_symmetric (p : Total) {t : ℝ} (ht : 0 < t) (x y : Total) :
    metric p ht x y = metric p ht y x := by
  obtain ⟨u, rfl⟩ := (cometricEquiv p ht).surjective x
  obtain ⟨v, rfl⟩ := (cometricEquiv p ht).surjective y
  simp only [metric, LinearEquiv.symm_apply_apply]
  simp only [cometricEquiv_apply, cometric_pair,
    round_comm u v, dotProduct_comm (momentum p u) (momentum p v)]

theorem tangent_cometric_iff (p x : Total) (t : ℝ) :
    tangent p (cometricHalf p t x) ↔ tangent p x := by
  change (_ ⬝ᵥ (x.1 + t • ((_ : Vec) ⨯₃ p.1)) = 0 ∧
    _ ⬝ᵥ (x.2 + t • ((_ : Vec) ⨯₃ p.2)) = 0) ↔ _
  simp [dotProduct_add, dotProduct_smul, tangent]

theorem tangent_flat_iff (p x : Total) {t : ℝ} (ht : 0 < t) :
    tangent p ((cometricEquiv p ht).symm x) ↔ tangent p x := by
  obtain ⟨u, rfl⟩ := (cometricEquiv p ht).surjective x
  rw [LinearEquiv.symm_apply_apply, cometricEquiv_apply]
  exact (tangent_cometric_iff p u t).symm

/-- Rotation about a unit normal acts isometrically on its orthogonal plane. -/
theorem cross_isometry (p x y : Vec) (hp : p ⬝ᵥ p = 1) (hy : p ⬝ᵥ y = 0) :
    (p ⨯₃ x) ⬝ᵥ (p ⨯₃ y) = x ⬝ᵥ y := by
  simp [cross_dot_cross, hp, hy]

/-- Equation (2) restricted to covectors pulled back from the first sphere. -/
theorem base_cometric (p : Total) (t : ℝ) (hp : p.1 ⬝ᵥ p.1 = 1) (x y : Vec)
    (hy : p.1 ⬝ᵥ y = 0) :
    round (x, 0) ((2 : ℝ) • cometricHalf p t (y, 0)) = (2 * (1+t)) * (x ⬝ᵥ y) := by
  have h : ∀ z : Total, round (x, 0) ((2 : ℝ) • z) = 2 * round (x, 0) z := by
    intro z
    simp [round, dotProduct_smul]
  rw [h, cometric_pair]
  have hm (w : Vec) : momentum p (w, 0) = p.1 ⨯₃ w := by simp [momentum]
  simp [round, hm, cross_isometry p.1 x y hp hy]
  ring

/-- The graph in Lemma 2.1, with its product-coordinate formula. -/
def lift (p : Total) (t : ℝ) (x : Vec) : Total :=
  (x, (t / (1+t)) • ((p.1 ⨯₃ x) ⨯₃ p.2))

theorem lift_tangent (p : Total) (t : ℝ) (x : Vec) (hx : p.1 ⬝ᵥ x = 0) :
    tangent p (lift p t x) := by
  simp [lift, tangent, hx, dotProduct_smul]

theorem cometric_base_vector (p : Total) (t : ℝ) (hp : p.1 ⬝ᵥ p.1 = 1) (x : Vec)
    (hx : p.1 ⬝ᵥ x = 0) :
    cometricHalf p t (x, 0) = ((1+t) • x, t • ((p.1 ⨯₃ x) ⨯₃ p.2)) := by
  have hxp : x ⬝ᵥ p.1 = 0 := (dotProduct_comm x p.1).trans hx
  have hm : momentum p (x, 0) = p.1 ⨯₃ x := by simp [momentum]
  change (x + t • (momentum p (x, 0) ⨯₃ p.1), 0 + t • (momentum p (x, 0) ⨯₃ p.2)) = _
  simp [hm, cross_cross_eq_smul_sub_smul, hp, hxp, add_smul]

theorem flat_lift (p : Total) {t : ℝ} (ht : 0 < t) (hp : p.1 ⬝ᵥ p.1 = 1)
    (x : Vec) (hx : p.1 ⬝ᵥ x = 0) :
    (cometricEquiv p ht).symm (lift p t x) = (1+t)⁻¹ • (x, 0) := by
  apply (cometricEquiv p ht).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, cometricEquiv_apply,
    cometric_base_vector p t hp x hx]
  ext i <;> simp [lift, smul_smul, div_eq_inv_mul, show 1 + t ≠ 0 by linarith]

/-- Pairing a horizontal lift with any total tangent vector depends only on
its projection. In particular, the lifts are orthogonal to all vertical vectors. -/
theorem lift_pair (p : Total) {t : ℝ} (ht : 0 < t) (hp : p.1 ⬝ᵥ p.1 = 1)
    (x : Vec) (hx : p.1 ⬝ᵥ x = 0) (y : Total) :
    metric p ht (lift p t x) y = (x ⬝ᵥ y.1) / (2 * (1+t)) := by
  rw [metric, flat_lift p ht hp x hx]
  simp [round, smul_dotProduct, div_eq_inv_mul]
  ring

/-- The projection of the graph is an isometry to the round base scaled by
`1 / (2(1+t))`. -/
theorem lift_isometry (p : Total) {t : ℝ} (ht : 0 < t) (hp : p.1 ⬝ᵥ p.1 = 1)
    (x y : Vec) (hx : p.1 ⬝ᵥ x = 0) :
    metric p ht (lift p t x) (lift p t y) = (x ⬝ᵥ y) / (2 * (1+t)) :=
  lift_pair p ht hp x hx _

/-- The graph in Lemma 2.1 is the entire horizontal tangent space. -/
theorem horizontal_iff (p : Total) {t : ℝ} (ht : 0 < t) (hp : p.1 ⬝ᵥ p.1 = 1)
    (x : Total) (hx : tangent p x) :
    (∀ v : Vec, p.2 ⬝ᵥ v = 0 → metric p ht x (0, v) = 0) ↔ x = lift p t x.1 := by
  constructor
  · intro hor
    let u := (cometricEquiv p ht).symm x
    have hu : tangent p u := (tangent_flat_iff p x ht).2 hx
    have hz := hor u.2 hu.2
    have hz' : u.2 ⬝ᵥ u.2 = 0 := by simpa [metric, round, u] using hz
    have h₂ : u.2 = 0 := dotProduct_self_eq_zero.mp hz'
    have hex : x = cometricHalf p t (u.1, 0) := by
      rw [← cometricEquiv_apply p ht, ← h₂]
      exact ((cometricEquiv p ht).apply_symm_apply x).symm
    rw [hex, cometric_base_vector p t hp u.1 hu.1]
    simp only [lift, map_smul, Prod.mk.injEq, true_and]
    ext i
    simp [← mul_assoc, div_mul_cancel₀ _ (show 1+t ≠ 0 by linarith)]
  · intro he v _
    rw [he, lift_pair p ht hp _ hx.1]
    simp

/-- The positive axis-space operator inverted in equation (1). -/
def axisOperator (p : Total) (t : ℝ) : Vec →ₗ[ℝ] Vec :=
  t⁻¹ • LinearMap.id + (momentum p).comp (rotation p)

theorem axis_energy (p : Total) (t : ℝ) (w : Vec) :
    w ⬝ᵥ axisOperator p t w = t⁻¹ * (w ⬝ᵥ w) + round (rotation p w) (rotation p w) := by
  change w ⬝ᵥ (t⁻¹ • w + momentum p (rotation p w)) = _
  rw [dotProduct_add, dotProduct_smul, adjoint, dotProduct_comm (momentum p _)]
  rfl

private theorem axis_injective (p : Total) {t : ℝ} (ht : 0 < t) :
    Function.Injective (axisOperator p t) := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro w hw
  have he := axis_energy p t w
  rw [hw, dotProduct_zero] at he
  apply dotProduct_self_eq_zero.mp
  by_contra hn
  have hp : 0 < w ⬝ᵥ w := lt_of_le_of_ne (dot_nonneg w) (Ne.symm hn)
  linarith [mul_pos (inv_pos.mpr ht) hp, round_nonneg (rotation p w)]

def axisEquiv (p : Total) {t : ℝ} (ht : 0 < t) : Vec ≃ₗ[ℝ] Vec :=
  LinearEquiv.ofInjectiveEndo (axisOperator p t) (axis_injective p ht)

/-- The Woodbury identity for the Cheeger metric in ambient round coordinates.
It identifies the inverse of `I + t PᵀP` with `I - Pᵀ(t⁻¹I + PPᵀ)⁻¹P`. -/
theorem woodbury (p : Total) {t : ℝ} (ht : 0 < t) (x : Total) :
    (cometricEquiv p ht).symm x =
      x - rotation p ((axisEquiv p ht).symm (momentum p x)) := by
  let w := (axisEquiv p ht).symm (momentum p x)
  have h : t⁻¹ • w + momentum p (rotation p w) = momentum p x :=
    (axisEquiv p ht).apply_symm_apply (momentum p x)
  have hm : momentum p (x - rotation p w) = t⁻¹ • w := by
    rw [map_sub, ← h, add_sub_cancel_right]
  apply (cometricEquiv p ht).injective
  rw [LinearEquiv.apply_symm_apply]
  change x = (x - rotation p w) + t • rotation p (momentum p (x - rotation p w))
  rw [hm, map_smul, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, sub_add_cancel]

theorem metric_woodbury (p : Total) {t : ℝ} (ht : 0 < t) (x y : Total) :
    metric p ht x y =
      (round x y - (momentum p y ⬝ᵥ (axisEquiv p ht).symm (momentum p x))) / 2 := by
  rw [metric, woodbury, ← adjoint, round_comm y]
  change ((x.1 - _) ⬝ᵥ y.1 + (x.2 - _) ⬝ᵥ y.2) / 2 = _
  simp only [sub_dotProduct, round]
  ring

end Petersen.Background
