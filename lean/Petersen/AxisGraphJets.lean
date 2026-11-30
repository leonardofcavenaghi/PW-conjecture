import Petersen.IntrinsicAxisCurvatureY
import Petersen.CertificateRiemannRawTwo
import Petersen.CertificateRiemannRawThree
import Petersen.CertificateRiemannSymmetry
import Petersen.GraphConvolution

/-! # Curvature derivatives of the axial graph planes in Appendix A -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open PowerSeries Filter Topology
open scoped ContDiff

def rayGerms {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) : CurvatureGerms := fun i j k l =>
  ⟨fun q => rayRiemann ax c s q i j k l,rayRiemann_smooth h ax i j k l⟩

theorem raySeries_pair {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    rayRiemannSeries h ax i j k l = rayRiemannSeries h ax k l i j := by
  apply congrArg taylor
  apply Subtype.ext
  funext q
  exact rayRiemann_pair h ax q i j k l

def axialGraph (ax : Axis) (c s : ℝ) (q : ℝ) (v : Vec) : ℝ :=
  rayCurvature ax c s q ![1,v 0,0,v 1] ![0,v 2,1,v 3]

theorem axialGraph_coeff {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (w : Vec) (n : ℕ) :
    coeff n (movingContraction (rayRiemannSeries h ax) w) =
      iteratedDeriv n (fun q => axialGraph ax c s q (q • w)) 0 / n.factorial := by
  apply coeff_movingContraction (rayGerms h ax)
  · intro k l
    apply Subtype.ext
    funext q
    exact rayRiemann_swap_left h ax q 3 2 k l
  · intro i j
    apply Subtype.ext
    funext q
    exact rayRiemann_swap_right h ax q i j 3 2

theorem axisPlane_stationary {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    Stationary (background c z) (axisPlane ax c s z) := by
  cases ax
  · exact axisX_stationary h
  · exact axisY_stationary h

theorem axisPlane_second {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    second (axisPlane ax c s z) = 0 := by
  cases ax
  · exact axisX_second h
  · exact axisY_second h

/-- The second derivative along any first-order displacement is the full
quadratic objective, including the second-order minor of the graph. -/
theorem axialGraph_objective {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (w : Vec) :
    4 * (iteratedDeriv 2 (fun q => axialGraph ax c s q (q • w)) 0 / 2) =
      objective (background c z) (axisPlane ax c s z) w := by
  rw [← show ((2:ℕ).factorial : ℝ) = 2 by norm_num, ← axialGraph_coeff h]
  rw [moving_objective _ (raySeries_pair h ax) _ (axisPlane ax c s z).displacement]
  have hm : movingMatrix (rayRiemannSeries h ax) = background c z := by
    rw [← graphMatrix_eq h]
    funext i j
    simp only [movingMatrix,component,rayRiemann_coeff_zero,graphMatrix]
  have hl : movingLinear (rayRiemannSeries h ax) = (axisPlane ax c s z).linearTerm := by
    unfold movingLinear component
    simp only [rayRiemann_coeff_one]
    cases ax
    · exact axisX_linear h _
    · exact axisY_linear h _
  have hv : component (rayRiemannSeries h ax) 2 0 2 0 2 = (axisPlane ax c s z).raw := by
    rw [component,rayRiemann_raw_two,axisRaw_eq h]
    cases ax <;> rfl
  rw [hm,hl,hv]

/-- At either axial test, the normalized quadratic and cubic coefficients
on the first-order optimizing plane are respectively zero and 1/144. -/
theorem axialGraph_jets {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    let w := (axisPlane ax c s z).displacement
    4 * (iteratedDeriv 2 (fun q => axialGraph ax c s q (q • w)) 0 / 2) = 0 ∧
    4 * (iteratedDeriv 3 (fun q => axialGraph ax c s q (q • w)) 0 / 6) = 1/144 := by
  dsimp only
  constructor
  · rw [axialGraph_objective h,(stationary_minimum h (axisPlane_stationary h ax)).1,axisPlane_second h]
  · rw [← show ((3:ℕ).factorial : ℝ) = 6 by norm_num, ← axialGraph_coeff h,
      movingContraction_third _ (raySeries_pair h ax)]
    convert (reducedAxis_coefficients h ax).2 using 1
    simp only [reducedAxisThird,component,rayRiemann_raw_three,rayRiemann_coeff_two,rayRiemann_coeff_one,
      rayRiemann_coeff_zero,mixedSecond_eq h]

end Petersen.Certificate.BackgroundJets
