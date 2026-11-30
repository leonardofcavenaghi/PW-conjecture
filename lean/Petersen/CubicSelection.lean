import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the two small amplitudes in Section 8

A homogeneous cubic is the diagonal of its trilinear polarization.
A difference of six values extracts its mixed coefficient at any background.
-/

namespace Petersen.CubicSelection

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The cubic polynomial obtained by fixing the background amplitudes at `u`
and perturbing along `v` and `w`. -/
def shiftedCubic (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v w : E) (c d : ℝ) : ℝ :=
  let x := u + c • v + d • w
  T x x x

/-- Coefficient of c d² in the pure family. No symmetry assumption on T is needed. -/
def mixedCoefficient (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (v w : E) : ℝ :=
  T v w w + T w v w + T w w v

theorem shifted_mixed_difference (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (u v w : E) (c d : ℝ) :
    let P := shiftedCubic T u v w
    P c d + P c (-d) - 2 * P c 0 -
      (P (-c) d + P (-c) (-d) - 2 * P (-c) 0) =
      4 * c * d ^ 2 * mixedCoefficient T v w := by
  simp [shiftedCubic, mixedCoefficient, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- A nonzero mixed coefficient suffices at every fixed background amplitude.
The six test points all lie in the prescribed open amplitude box. -/
theorem exists_small_nonzero (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v w : E)
    (h : mixedCoefficient T v w ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c d : ℝ, |c| < ε ∧ |d| < ε ∧ shiftedCubic T u v w c d ≠ 0 := by
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  have hsmall : |r| < ε := by rw [abs_of_pos hr]; exact half_lt_self hε
  have hnsmall : |-r| < ε := by rwa [abs_neg]
  have hzsmall : |(0:ℝ)| < ε := by simpa
  by_contra! hall
  have hid := shifted_mixed_difference T u v w r r
  dsimp only at hid
  rw [hall r r hsmall hsmall, hall r (-r) hsmall hnsmall, hall r 0 hsmall hzsmall,
      hall (-r) r hnsmall hsmall, hall (-r) (-r) hnsmall hnsmall, hall (-r) 0 hnsmall hzsmall]
    at hid
  have hnz : 4 * r * r^2 * mixedCoefficient T v w ≠ 0 :=
    mul_ne_zero (by positivity) h
  exact hnz (by linarith [hid])

end Petersen.CubicSelection
