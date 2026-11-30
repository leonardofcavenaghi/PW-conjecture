import Petersen.Perturbation

/-! # Restrictions of the first perturbation to the background tori

The induced first variation in angular coordinates has constant components
on each torus. The variable axes in the first two channels lie in its equator.
-/

noncomputable section
namespace Petersen.Perturbation

open Background Matrix
open scoped Matrix

private theorem rotation_momentum {p : Background.Total} {b : Vec} (h : Equatorial p b) (w : Vec) :
    momentum p (rotation p w) ⬝ᵥ b = 2*(w ⬝ᵥ b) := by
  change (p.1 ⨯₃ (w ⨯₃ p.1) + p.2 ⨯₃ (w ⨯₃ p.2)) ⬝ᵥ b = _
  simp [cross_cross_eq_smul_sub_smul', h.first_unit, h.second_unit, add_dotProduct,
    sub_dotProduct, smul_dotProduct, h.first_perp, h.second_perp]
  ring

theorem rotation_flat_angular {p : Background.Total} {b : Vec} (h : Equatorial p b)
    {t : ℝ} (ht : 0 < t) (w : Vec) (u v : ℝ) :
    flat p ht (rotation p w) (angular p b u v) = (u+v)/(2*(1+2*t)) * (w ⬝ᵥ b) := by
  change metric p ht (rotation p w) (angular p b u v) = _
  rw [metric_symmetric, metric_woodbury, adjoint, angular_momentum h,
    axis_inverse_angular h ht, dotProduct_smul, smul_dotProduct, rotation_momentum h,
    dotProduct_comm b w]
  simp only [smul_eq_mul]
  field_simp [show 1+2*t ≠ 0 by linarith]
  ring

theorem J_flat_angular {p : Background.Total} {b : Vec} (h : Equatorial p b)
    {t : ℝ} (ht : 0 < t) (w : Vec) (u v : ℝ) :
    flat p ht (J p w) (angular p b u v) = (u-v)/2 * (w ⬝ᵥ b) := by
  change metric p ht (J p w) (angular p b u v) = _
  rw [metric_symmetric, metric_woodbury, angular_momentum h, axis_inverse_angular h ht,
    dotProduct_smul]
  have hm : momentum p (J p w) ⬝ᵥ b = 0 := by
    change (p.1 ⨯₃ (w ⨯₃ p.1) + p.2 ⨯₃ (-(w ⨯₃ p.2))) ⬝ᵥ b = _
    simp [cross_cross_eq_smul_sub_smul', h.first_unit, h.second_unit,
      sub_dotProduct, smul_dotProduct, h.first_perp, h.second_perp]
  rw [hm]
  simp [round, J, angular, smul_dotProduct, cross_dot_cross, h.first_unit, h.second_unit,
    h.first_perp, h.second_perp, dotProduct_comm b p.1, dotProduct_comm b p.2, dotProduct_comm b w]
  ring

theorem V_flat_angular {p : Background.Total} {b : Vec} (h : Equatorial p b)
    {t : ℝ} (ht : 0 < t) (w : Vec) (u v : ℝ) :
    flat p ht (V p w) (angular p b u v) =
      ((v - t/(1+2*t)*(u+v))/2) * (w ⬝ᵥ b) := vertical_pair_angular h ht w u v

theorem tensorA_torus {p : Background.Total} {b : Vec} (h : Equatorial p b)
    {t : ℝ} (ht : 0 < t) (u v u' v' : ℝ) :
    tensorA p ht (angular p b u v) (angular p b u' v') = 0 := by
  simp [tensorA, sym_apply, V_flat_angular h ht, add_dotProduct, h.first_perp, h.second_perp]

theorem tensorB_torus {p : Background.Total} {b : Vec} (h : Equatorial p b)
    {t : ℝ} (ht : 0 < t) (u v u' v' : ℝ) :
    tensorB p ht (angular p b u v) (angular p b u' v') = 0 := by
  simp [tensorB, sym_apply, V_flat_angular h ht, rotation_flat_angular h ht, -map_add, -map_sub,
    add_dotProduct, sub_dotProduct, h.first_perp, h.second_perp]

/-- The right side depends only on the axis and angular velocities. -/
def firstAngular (t : ℝ) (a : Amplitudes) (b : Vec) (u v u' v' : ℝ) : ℝ :=
  let k := fun (w : Vec) (u v : ℝ) => (u+v)/(2*(1+2*t)) * (w ⬝ᵥ b)
  let V' := fun (u v : ℝ) => ((v - t/(1+2*t)*(u+v))/2) * (ez ⬝ᵥ b)
  a.c * k ez u v * k ez u' v' +
    a.d * (k ex u v * V' u' v' + V' u v * k ex u' v') / 2

theorem first_on_torus {p : Background.Total} {b : Vec} (h : Equatorial p b)
    {t : ℝ} (ht : 0 < t) (a : Amplitudes) (u v u' v' : ℝ) :
    first p ht a (angular p b u v) (angular p b u' v') = firstAngular t a b u v u' v' := by
  simp [first, firstAngular, sym_apply, tensorA_torus h, tensorB_torus h, V_flat_angular h ht,
    rotation_flat_angular h ht]
  ring

end Petersen.Perturbation
