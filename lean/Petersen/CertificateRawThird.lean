import Petersen.CertificateChristoffel

/-! # Raw cubic curvature of the unshifted angular plane -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

def rawThirdValue (ax : Axis) (z : ℝ) := match ax with
  | .x => -(5*z^2 + 45*z - 54)/(3456*(z + 3)^2)
  | .y => -z*(z - 13)/(3456*(z + 3)^2)

set_option maxHeartbeats 4000000 in
theorem rawThird_eq {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    thirdRaw ax c s = rawThirdValue ax z := by
  have g00 (i) : firstGamma ax.channel c s 0 0 i = _ := gammaOne_eq h ax 0 i
  have g02 (i) : firstGamma ax.channel c s 0 2 i = _ := gammaOne_eq h ax 1 i
  have g22 (i) : firstGamma ax.channel c s 2 2 i = _ := gammaOne_eq h ax 2 i
  have k00 (i) : gammaSecond ax c s 0 0 i = _ := gammaTwo_eq h ax 0 i
  have k02 (i) : gammaSecond ax c s 0 2 i = _ := gammaTwo_eq h ax 1 i
  have k22 (i) : gammaSecond ax c s 2 2 i = _ := gammaTwo_eq h ax 2 i
  simp only [thirdRaw, firstInverse_eq h, thirdUpper_quadratic h, neg_zero, zero_add,
    g00,g02,g22,k00,k02,k22]
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  cases ax <;> simp [rawThirdValue, invOne, gammaOneTT, gammaTwoTT, cometric, dot3,
    Fin.sum_univ_succ] <;> field_simp [h3] <;> grind only [h.cos_sq,h.sin_sq]

end Petersen.Certificate.BackgroundJets
