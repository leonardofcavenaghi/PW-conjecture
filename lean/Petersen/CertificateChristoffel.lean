import Petersen.CertificateInverseTable

/-! # Lower Christoffel symbols and inverse metric for the two axis calculations -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

private theorem jet_add (v w : Jet₂) : v+w = v.add w := rfl
private theorem jet_mul (v w : Jet₂) : v*w = v.mul w := rfl
private theorem jet_sub (v w : Jet₂) : v-w = v.sub w := rfl

/-- Pairs of angular tangent vectors `(00,02,22)`. -/
def tangentPairs : Fin 3 → Fin 4 × Fin 4 := ![(0,0),(0,2),(2,2)]

def gammaOneTT (ax : Axis) (c s z : ℝ) : Fin 3 → Vec := match ax with
  | .x => ![![0, -(z^2 - 9*z + 36)/(72*(z + 3)^2), 0, -c*(z - 3)/(12*(z + 3)^2)],
      ![0, (z^2 - 39*z + 90)/(144*(z + 3)^2), 0, c*(z - 6)/(12*(z + 3)^2)],
      ![0, (z^2 + 21*z - 18)/(36*(z + 3)^2), 0, c/(z + 3)^2]]
  | .y => ![![0, c*s*(z - 9)/(72*(z + 3)^2), 0, -s*(7*z - 3)/(72*(z + 3)^2)],
      ![0, -c*s*(z - 33)/(144*(z + 3)^2), 0, s*(13*z - 33)/(144*(z + 3)^2)],
      ![0, -c*s*(z + 15)/(36*(z + 3)^2), 0, s*(z + 27)/(36*(z + 3)^2)]]

def gammaTwoTT (ax : Axis) (c s z : ℝ) : Fin 3 → Vec := match ax with
  | .x => ![![c*s*(z - 3)/(288*(z + 3)^2), (11*z + 21)/(864*(z + 3)), -c*s*(2*z - 3)/(144*(z + 3)^2), -c/(144*(z + 3))],
      ![c*s/(48*(z + 3)^2), -(z - 3)/(864*(z + 3)), c*s*(z - 3)/(72*(z + 3)^2), c/(288*(z + 3))],
      ![-c*s/(72*(z + 3)), -(z - 3)/(216*(z + 3)), c*s/(12*(z + 3)^2), c/(72*(z + 3))]]
  | .y => ![![-c*s*(z + 1)/(288*(z + 3)^2), -c*s/(432*(z + 3)), c*s*(2*z + 3)/(144*(z + 3)^2), -s/(216*(z + 3))],
      ![-c*s/(144*(z + 3)^2), c*s/(864*(z + 3)), -c*s*(z + 1)/(72*(z + 3)^2), s/(432*(z + 3))],
      ![c*s/(72*(z + 3)), c*s/(216*(z + 3)), -c*s/(36*(z + 3)^2), s/(108*(z + 3))]]

local macro "jet_entry" h:ident "," c:ident "," z:ident : tactic =>
  `(tactic|
    (have h3 : $z+3 ≠ (0:ℝ) := (add_pos (GenericAngle.pos $h) (by norm_num : (0:ℝ)<3)).ne'
     have hden : 4-$c*$c = $z+3 := by nlinarith only [GenericAngle.cos_sq $h]
     simp [invOne, gammaOneTT, gammaTwoTT, tangentPairs, Axis.channel, firstInverse,
       firstGamma, gammaSecond, assembledSecond, thirdUpper00, verticalPair, liftedRow,
       verticalInverse, liftJet, roundInv₂, iVert, iBase, momenta, firstTensor,
       prescribedAxis, Fin.sum_univ_succ, cometric, sphere, basisDir, cross3, dot3,
       axisCorrection, scalar, reciprocal, jet_add, jet_mul, jet_sub, add, sub, mul, hden] <;>
       field_simp [h3] <;> grind only [GenericAngle.sin_sq $h, GenericAngle.cos_sq $h]))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem thirdUpper_quadratic {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    (thirdUpper00 ax c s).quadratic = 0 := by
  cases ax <;> jet_entry h,c,z

set_option maxHeartbeats 3600000 in
theorem firstInverse_eq {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    firstInverse ax c s = invOne ax c s z := by
  funext i j
  cases ax <;> fin_cases i <;> fin_cases j <;> jet_entry h,c,z

set_option maxHeartbeats 3000000 in
theorem gammaOne_eq {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (r : Fin 3) (i : Fin 4) :
    firstGamma ax.channel c s (tangentPairs r).1 (tangentPairs r).2 i =
      gammaOneTT ax c s z r i := by
  cases ax <;> fin_cases r <;> fin_cases i <;> jet_entry h,c,z

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem gammaTwo_eq {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (r : Fin 3) (i : Fin 4) :
    gammaSecond ax c s (tangentPairs r).1 (tangentPairs r).2 i =
      gammaTwoTT ax c s z r i := by
  cases ax <;> fin_cases r <;> fin_cases i <;> jet_entry h,c,z

set_option maxHeartbeats 3600000 in
theorem gammaTwo_reversed {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i : Fin 4) :
    gammaSecond ax c s 2 0 i = gammaTwoTT ax c s z 1 i := by
  cases ax <;> fin_cases i <;> jet_entry h,c,z

end Petersen.Certificate.BackgroundJets
