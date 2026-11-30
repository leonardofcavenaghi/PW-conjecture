import Petersen.CertificateCubicJets

/-! # Principal curvature term for the first mixed plane variations at order two -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

def principalSecond (ax : Axis) (c s : ℝ) (i j k l : Fin 4) :=
  let K := assembledSecond ax c s
  let dd a b m n :=
    (K (basisDir m + basisDir n) a b).quadratic -
    (K (basisDir m) a b).quadratic - (K (basisDir n) a b).quadratic
  (dd i l j k + dd j k i l - dd i k j l - dd j l i k)/2

def mixedPrincipal (ax : Axis) (c s z : ℝ) : Vec := match ax with
  | .x => ![-c*s*(z - 12)/(216*(z + 3)^2),
      -s*(23*z - 51)/(864*(z + 3)^2),
      c*s*(z + 15)/(864*(z + 3)^2),
      -s*(z - 21)/(864*(z + 3)^2)]
  | .y => ![-(4*z^2 - 35*z - 21)/(864*(z + 3)^2),
      c*(11*z + 3)/(432*(z + 3)^2),
      (z^2 + 7*z - 12)/(864*(z + 3)^2),
      -c*(z + 15)/(864*(z + 3)^2)]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem mixedPrincipal_eq {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i : Fin 4) :
    principalSecond ax c s 0 2 (graphPairs i).1 (graphPairs i).2 = mixedPrincipal ax c s z i := by
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  cases ax <;> fin_cases i <;>
    simp [principalSecond, mixedPrincipal, graphPairs, Axis.channel, assembledSecond,
      verticalPair, liftedRow, verticalInverse, liftJet, roundInv₂, iVert, iBase, momenta,
      firstTensor, prescribedAxis, sphere, basisDir, cross3, dot3, axisCorrection, scalar,
      reciprocal, (show ∀ v w : Jet₂, v+w = v.add w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v*w = v.mul w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v-w = v.sub w from fun _ _=>rfl), add, sub, mul, hden] <;>
      field_simp [h3] <;> grind only [h.sin_sq, h.cos_sq]

end Petersen.Certificate.BackgroundJets
