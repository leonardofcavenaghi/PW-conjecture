import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rational functions in Lemma 5.1

The variable `z` stands for the square of the sine of the relative angle. -/

namespace Petersen.Coefficients

/-- The diagonal coefficient for the tensor `a` at parameter one. -/
noncomputable def faa (z : ℝ) : ℝ :=
  (9*z^5 - 14380*z^4 - 274890*z^3 - 2063736*z^2 + 18552897*z - 2808540) /
  (25600*(z+3)^3*(z+15))

/-- The diagonal coefficient for the tensor `b'` at parameter one. -/
noncomputable def fbb (z : ℝ) : ℝ :=
  (-225*z^6 + 4863*z^5 - 173431*z^4 - 1822014*z^3 - 5546259*z^2 +
    1674567*z + 1979235) / (2304*(z+3)^3*(z+15))

theorem faa_partial_fractions {z : ℝ} (hz : 0 ≤ z) :
    faa z = 9*z/25600 - 3649/6400 + 15987/(1280*(z+15)) -
      30723/(3200*(z+3)) + 645183/(6400*(z+3)^2) - 92169/(400*(z+3)^3) := by
  unfold faa
  field_simp [show z + 3 ≠ 0 by linarith, show z + 15 ≠ 0 by linarith]
  ring

theorem fbb_partial_fractions {z : ℝ} (hz : 0 ≤ z) :
    fbb z = -25*z^2/256 + 3421*z/768 - 383293/2304 + 489845/(192*(z+15)) -
      231/(8*(z+3)) + 4851/(16*(z+3)^2) - 693/(z+3)^3 := by
  unfold fbb
  field_simp [show z + 3 ≠ 0 by linarith, show z + 15 ≠ 0 by linarith]
  ring

/-- The closed forms for the angular means from Lemma 5.1. -/
noncomputable def meanAA : ℝ := (10658 * Real.sqrt 15 - 29183) / 51200
noncomputable def meanBB : ℝ := (783752 * Real.sqrt 15 - 3025967) / 18432

theorem meanAA_pos : 0 < meanAA := by
  have h : (29183 / 10658 : ℝ) < Real.sqrt 15 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold meanAA
  linarith

theorem meanBB_pos : 0 < meanBB := by
  have h : (3025967 / 783752 : ℝ) < Real.sqrt 15 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold meanBB
  linarith

end Petersen.Coefficients
