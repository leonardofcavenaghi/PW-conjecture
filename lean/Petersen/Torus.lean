import Petersen.Background
import Mathlib.Tactic.FieldSimp

/-! # Angular tangent vectors to the flat tori

Pointwise restriction of the Cheeger metric to the equatorial product `T_b`
(Section 2), and contractions entering the linearized curvature in Lemma 3.1.
-/

noncomputable section
namespace Petersen.Background
open Matrix
open scoped Matrix

/-- The two sphere points lie on the great circle normal to the unit axis `b`. -/
structure Equatorial (p : Total) (b : Vec) : Prop where
  axis_unit : b ⬝ᵥ b = 1
  first_unit : p.1 ⬝ᵥ p.1 = 1
  second_unit : p.2 ⬝ᵥ p.2 = 1
  first_perp : p.1 ⬝ᵥ b = 0
  second_perp : p.2 ⬝ᵥ b = 0

def angular (p : Total) (b : Vec) (a₁ a₂ : ℝ) : Total :=
  (a₁ • (b ⨯₃ p.1), a₂ • (b ⨯₃ p.2))

theorem angular_tangent (p : Total) (b : Vec) (a₁ a₂ : ℝ) :
    tangent p (angular p b a₁ a₂) := by simp [angular, tangent, dotProduct_smul]

theorem angular_momentum {p : Total} {b : Vec} (h : Equatorial p b) (a₁ a₂ : ℝ) :
    momentum p (angular p b a₁ a₂) = (a₁+a₂) • b := by
  change p.1 ⨯₃ (a₁ • (b ⨯₃ p.1)) + p.2 ⨯₃ (a₂ • (b ⨯₃ p.2)) = _
  simp only [map_smul, cross_cross_eq_smul_sub_smul', h.first_unit, h.second_unit,
    dotProduct_comm b p.1, dotProduct_comm b p.2, h.first_perp, h.second_perp,
    one_smul, zero_smul, sub_zero, add_smul]

theorem angular_round {p : Total} {b : Vec} (h : Equatorial p b) (a₁ a₂ c₁ c₂ : ℝ) :
    round (angular p b a₁ a₂) (angular p b c₁ c₂) = a₁*c₁+a₂*c₂ := by
  simp [round, angular, smul_dotProduct, dotProduct_smul, cross_dot_cross, h.axis_unit,
    h.first_unit, h.second_unit, h.first_perp, h.second_perp]
  ring

theorem axis_inverse_angular {p : Total} {b : Vec} (h : Equatorial p b) {t : ℝ} (ht : 0 < t)
    (a : ℝ) : (axisEquiv p ht).symm (a • b) = (t / (1+2*t) * a) • b := by
  apply (axisEquiv p ht).injective
  rw [LinearEquiv.apply_symm_apply, map_smul]
  have hrot : rotation p b = angular p b 1 1 := by simp [rotation, angular]
  change a • b = _ • (t⁻¹ • b + momentum p (rotation p b))
  rw [hrot, angular_momentum h, ← add_smul, smul_smul]
  congr 1
  field_simp [ht.ne', show 1+2*t ≠ 0 by linarith]
  ring

/-- Equation (3), evaluated on arbitrary angular tangent vectors. The formula
has no dependence on either angular coordinate. -/
theorem angular_metric {p : Total} {b : Vec} (h : Equatorial p b) {t : ℝ} (ht : 0 < t)
    (a₁ a₂ c₁ c₂ : ℝ) :
    metric p ht (angular p b a₁ a₂) (angular p b c₁ c₂) =
      (a₁*c₁ + a₂*c₂ - (t / (1+2*t)) * (a₁+a₂) * (c₁+c₂)) / 2 := by
  rw [metric_woodbury, angular_round h, angular_momentum h, angular_momentum h,
    axis_inverse_angular h ht, smul_dotProduct, dotProduct_smul, h.axis_unit]
  simp only [smul_eq_mul, mul_one]
  ring

def frameX (p : Total) (b : Vec) := angular p b 1 1
def frameY (p : Total) (b : Vec) := angular p b (-1) 1

theorem frame_gram {p : Total} {b : Vec} (h : Equatorial p b) {t : ℝ} (ht : 0 < t) :
    metric p ht (frameX p b) (frameX p b) = 1/(1+2*t) ∧
    metric p ht (frameY p b) (frameY p b) = 1 ∧
    metric p ht (frameX p b) (frameY p b) = 0 := by
  simp [frameX, frameY, angular_metric h ht]
  field_simp [show 1+2*t ≠ 0 by linarith]
  ring

theorem frame_area_sq {p : Total} {b : Vec} (h : Equatorial p b) {t : ℝ} (ht : 0 < t) :
    metric p ht (frameX p b) (frameX p b) * metric p ht (frameY p b) (frameY p b) -
      metric p ht (frameX p b) (frameY p b)^2 = 1/(1+2*t) := by
  obtain ⟨hX, hY, hXY⟩ := frame_gram h ht
  rw [hX, hY, hXY]
  ring

/-- The slopes of the angular part of the horizontal distribution satisfy
`(1+t)a₂ = t a₁`. -/
theorem angular_horizontal {p : Total} {b : Vec} (h : Equatorial p b) {t : ℝ} (ht : 0 < t)
    (a₁ a₂ : ℝ) :
    (∀ v : Vec, p.2 ⬝ᵥ v = 0 → metric p ht (angular p b a₁ a₂) (0, v) = 0) ↔
      a₂ = t/(1+t) * a₁ := by
  rw [horizontal_iff p ht h.first_unit _ (angular_tangent p b a₁ a₂)]
  simp only [angular, lift, Prod.mk.injEq, true_and, map_smul, cross_cross_eq_smul_sub_smul',
    h.first_unit, dotProduct_comm b p.1, h.first_perp, one_smul, zero_smul, sub_zero,
    LinearMap.smul_apply, smul_smul]
  constructor
  · intro he
    have hh := congrArg (fun z : Vec => z ⬝ᵥ b ⨯₃ p.2) he
    simpa [smul_dotProduct, cross_dot_cross, h.second_unit, h.axis_unit, h.second_perp] using hh
  · intro he
    rw [he]

/-- The vertical rotation field restricted to its pairing with angular vectors.
The result depends on the fixed axis `w` only through its component along `b`. -/
theorem vertical_pair_angular {p : Total} {b : Vec} (h : Equatorial p b) {t : ℝ} (ht : 0 < t)
    (w : Vec) (a₁ a₂ : ℝ) :
    metric p ht (0, w ⨯₃ p.2) (angular p b a₁ a₂) =
      ((a₂ - t/(1+2*t)*(a₁+a₂)) / 2) * (w ⬝ᵥ b) := by
  rw [metric_symmetric, metric_woodbury, angular_momentum h, axis_inverse_angular h ht]
  have hp : momentum p (0, w ⨯₃ p.2) = w - (w ⬝ᵥ p.2) • p.2 := by
    change p.1 ⨯₃ 0 + p.2 ⨯₃ (w ⨯₃ p.2) = _
    simp [cross_cross_eq_smul_sub_smul', h.second_unit]
  rw [hp]
  simp [round, angular, smul_dotProduct, dotProduct_smul, sub_dotProduct,
    cross_dot_cross, h.second_unit, dotProduct_comm b p.2, h.second_perp,
    dotProduct_comm b w]
  ring

theorem vertical_frame {p : Total} {b : Vec} (h : Equatorial p b) {t : ℝ} (ht : 0 < t)
    (w : Vec) :
    metric p ht (0, w ⨯₃ p.2) (frameX p b) = (w ⬝ᵥ b)/(2*(1+2*t)) ∧
    metric p ht (0, w ⨯₃ p.2) (frameY p b) = (w ⬝ᵥ b)/2 := by
  simp [frameX, frameY, vertical_pair_angular h ht]
  constructor
  · field_simp [show 1+2*t ≠ 0 by linarith]
    ring
  · ring

end Petersen.Background
