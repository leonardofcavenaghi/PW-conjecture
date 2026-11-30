import Petersen.FlatTensors
import Mathlib.Tactic.LinearCombination

/-! # Reflection in a great circle (Sections 2, 5 and 6)

Under a reflection the axis of a rotation is an axial vector. This sign
also applies when the rotation axis is itself a function of the two points.
-/

noncomputable section
namespace Petersen.Reflection
open Background Matrix
open scoped Matrix

def reflect (b : Vec) : Vec →ₗ[ℝ] Vec :=
  LinearMap.id - (2 : ℝ) • (dotProductBilin ℝ ℝ b).smulRight b

theorem reflect_apply (b x : Vec) : reflect b x = x - (2*(b ⬝ᵥ x)) • b := by
  simp [reflect, smul_smul, dotProductBilin]

def both (b : Vec) : Background.Total →ₗ[ℝ] Background.Total :=
  (reflect b).prodMap (reflect b)

theorem dot_reflect {b : Vec} (hb : b ⬝ᵥ b = 1) (x y : Vec) :
    reflect b x ⬝ᵥ reflect b y = x ⬝ᵥ y := by
  simp only [reflect_apply, sub_dotProduct, dotProduct_sub, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hb, dotProduct_comm x b]
  ring

theorem cross_reflect {b : Vec} (hb : b ⬝ᵥ b = 1) (x y : Vec) :
    reflect b x ⨯₃ reflect b y = -reflect b (x ⨯₃ y) := by
  have h : b 0*b 0 + b 1*b 1 + b 2*b 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using hb
  ext i
  fin_cases i <;> simp [cross_apply, reflect_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val, vecHead, vecTail]
  · linear_combination 2*(x 2*y 1-x 1*y 2)*h
  · linear_combination 2*(x 0*y 2-x 2*y 0)*h
  · linear_combination 2*(x 1*y 0-x 0*y 1)*h

theorem momentum_reflect {b : Vec} (hb : b ⬝ᵥ b = 1) (p v : Background.Total) :
    momentum (both b p) (both b v) = -(reflect b (momentum p v)) := by
  change reflect b p.1 ⨯₃ reflect b v.1 + reflect b p.2 ⨯₃ reflect b v.2 =
    -(reflect b (p.1 ⨯₃ v.1 + p.2 ⨯₃ v.2))
  rw [cross_reflect hb, cross_reflect hb, map_add, neg_add]

theorem rotation_reflect {b : Vec} (hb : b ⬝ᵥ b = 1) (p : Background.Total) (w : Vec) :
    rotation (both b p) (reflect b w) = -(both b (rotation p w)) :=
  Prod.ext (cross_reflect hb w p.1) (cross_reflect hb w p.2)

theorem cometric_reflect {b : Vec} (hb : b ⬝ᵥ b = 1) (p v : Background.Total) (t : ℝ) :
    cometricHalf (both b p) t (both b v) = both b (cometricHalf p t v) := by
  change both b v + t • rotation (both b p) (momentum (both b p) (both b v)) =
    both b (v + t • rotation p (momentum p v))
  rw [momentum_reflect hb, map_neg, rotation_reflect hb, neg_neg, map_add, map_smul]

/-- Simultaneous reflection is an isometry of the actual pointwise Cheeger
pairing. In particular tangent and normal eigenspaces are perpendicular. -/
theorem metric_reflect {b : Vec} (hb : b ⬝ᵥ b = 1) (p v w : Background.Total) {t : ℝ} (ht : 0 < t) :
    metric (both b p) ht (both b v) (both b w) = metric p ht v w := by
  obtain ⟨u, rfl⟩ := (cometricEquiv p ht).surjective v
  rw [cometricEquiv_apply, ← cometric_reflect hb, ← cometricEquiv_apply _ ht, ← cometricEquiv_apply _ ht]
  simp only [metric, LinearEquiv.symm_apply_apply]
  change (reflect b u.1 ⬝ᵥ reflect b w.1 + reflect b u.2 ⬝ᵥ reflect b w.2)/2 = _
  rw [dot_reflect hb, dot_reflect hb]
  rfl

theorem fixed_point {p : Background.Total} {b : Vec} (h : Equatorial p b) : both b p = p := by
  apply Prod.ext
  · change reflect b p.1 = p.1
    simp [reflect_apply, dotProduct_comm b, h.first_perp]
  · change reflect b p.2 = p.2
    simp [reflect_apply, dotProduct_comm b, h.second_perp]

theorem metric_even_odd {p : Background.Total} {b : Vec} (h : Equatorial p b)
    (v w : Background.Total) (hv : both b v = v) (hw : both b w = -w) {t : ℝ} (ht : 0 < t) :
    metric p ht v w = 0 := by
  have H := metric_reflect h.axis_unit p v w ht
  rw [fixed_point h, hv, hw] at H
  change Perturbation.flat p ht v (-w) = Perturbation.flat p ht v w at H
  rw [map_neg] at H
  change Perturbation.flat p ht v w = 0
  linarith

end Petersen.Reflection
