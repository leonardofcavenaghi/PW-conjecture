import Petersen.MixedActualHalfTurn

/-! # A two-parameter frame through the north flat-axis torus -/

noncomputable section
open Matrix
open Real hiding Angle
open scoped ContDiff Matrix
namespace Petersen.MixedHalfTurn
open Background Perturbation AngularChart AngularVariation
local notation "V₃" => Background.Vec
local notation "T" => Background.Total

/-- Tilt around two horizontal directions, in longitude and latitude coordinates. -/
def axis (q : Angle) : V₃ := ![sin q.1*cos q.2, sin q.2, cos q.1*cos q.2]
def east (q : Angle) : V₃ := ![cos q.1,0,-sin q.1]

theorem axis_smooth : ContDiff ℝ ∞ axis := by
  apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [axis,Matrix.cons_val_two] <;> fun_prop

theorem east_smooth : ContDiff ℝ ∞ east := by
  apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [east,Matrix.cons_val_two] <;> fun_prop

@[simp] theorem axis_zero : axis 0 = ez := by simp [axis,ez]
@[simp] theorem east_zero : east 0 = ex := by simp [east,ex]

private theorem turn_three (x y z : ℝ) : turn ![x,y,z] = ![-x,-y,z] := by
  ext i; fin_cases i <;> simp [turn_apply,Reflection.reflect_apply,ez,Matrix.cons_val_two]; ring

theorem axis_neg (q : Angle) : axis (-q) = turn (axis q) := by simp [axis,turn_three]
theorem east_neg (q : Angle) : east (-q) = -turn (east q) := by
  ext i; fin_cases i <;> simp [east,turn_three,Matrix.cons_val_two]

private theorem centered (q : Angle) : Equatorial (east q,east q) (axis q) := by
  have hb : axis q ⬝ᵥ axis q = 1 := by
    simp [axis]
    linear_combination (cos q.2)^2*(sin_sq_add_cos_sq q.1) + sin_sq_add_cos_sq q.2
  have he : east q ⬝ᵥ east q = 1 := by
    simp [east]; nlinarith [sin_sq_add_cos_sq q.1]
  have ho : east q ⬝ᵥ axis q = 0 := by simp [east,axis]; ring
  exact ⟨hb,he,he,ho,ho⟩

def points (q v : Angle) : T := (circle (east q) (axis q) v.1,circle (east q) (axis q) v.2)

theorem equatorial (q v : Angle) : Equatorial (points q v) (axis q) := by
  have h := equatorial_param (centered q) (angleVector v)
  simpa [points,param,angleVector] using h

theorem circle_turn (p b : V₃) (u : ℝ) : circle (turn p) (turn b) u = turn (circle p b u) := by
  simp [circle,turn_cross]

private theorem circle_pi (p b : V₃) (u : ℝ) : circle (-p) b (u+π) = circle p b u := by
  simp only [circle,cos_add_pi,sin_add_pi,map_neg,neg_smul,smul_neg,neg_neg]

theorem points_turn (q v : Angle) : points (-q) (v.1+π,v.2+π) = bothTurn (points q v) := by
  simp only [points,east_neg,axis_neg,circle_pi,circle_turn]; rfl

theorem points_periodic₁ (q : Angle) (x y : ℝ) : points q (x+2*π,y) = points q (x,y) := by simp [points,circle]
theorem points_periodic₂ (q : Angle) (x y : ℝ) : points q (x,y+2*π) = points q (x,y) := by simp [points,circle]

/-- The differential sends the two tilt coordinates to the two standard
horizontal coordinates of the normal vector. -/
theorem axis_speed (w : Angle) : HasDerivAt (fun t : ℝ => axis (t • w)) ![w.1,w.2,0] 0 := by
  apply hasDerivAt_pi.mpr; intro i
  have h₁ : HasDerivAt (fun t : ℝ => t*w.1) w.1 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const w.1
  have h₂ : HasDerivAt (fun t : ℝ => t*w.2) w.2 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const w.2
  fin_cases i
  · simpa [axis] using h₁.sin.mul h₂.cos
  · simpa [axis] using h₂.sin
  · simpa [axis,Matrix.cons_val_two] using h₁.cos.mul h₂.cos

end Petersen.MixedHalfTurn
