import Petersen.CertificatePerturbationJets

/-! # The second variation at the unshifted plane for the diagonal channels -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets

open Jet₂

/-- On the relative-angle ray the vertical background block is diagonal.
Completing the square gives the second coefficient of the upper block as
`D C₀⁻¹ Dᵀ` for both diagonal channels. -/
def diagonalCorrection (C : Channel) (c s : ℝ) : Jet₂ :=
  let G := metricJet c s (basisDir 2)
  let H := firstTensor C c s (basisDir 2)
  let lift := (scalar 0-G 0 2)*reciprocal (G 2 2)
  let d j := H 0 j + lift*H 2 j
  (d 2*d 2)*reciprocal (G 2 2) + (d 3*d 3)*reciprocal (G 3 3)

/-- Only the second spatial derivative of the upper block in direction 2
survives in the principal part. Both background `TT` Christoffel factors
vanish in this chart. -/
def rawDiagonal (C : Channel) (c s : ℝ) :=
  let H := firstGamma C c s
  (-(diagonalCorrection C c s).quadratic) +
    ∑ i, ∑ j, cometric c s i j * (H 0 2 i * H 2 0 j - H 0 0 i * H 2 2 j)

private theorem jet_add (v w : Jet₂) : v+w = v.add w := rfl
private theorem jet_mul (v w : Jet₂) : v*w = v.mul w := rfl
private theorem jet_sub (v w : Jet₂) : v-w = v.sub w := rfl

def verticalJet (c s z : ℝ) : Jet₂ :=
  ⟨1/(z+3), -2*c*s/(z+3)^2, -3*(z^2-z+4)/(z+3)^3⟩

set_option maxHeartbeats 1600000 in
theorem metricEntries {c s z : ℝ} (h : GenericAngle c s z) :
    let G := metricJet c s (basisDir 2)
    G 0 2 = ⟨-1/6,0,1/6⟩ ∧ G 2 2 = ⟨1/3,0,-2/3⟩ ∧
      G 2 3 = scalar 0 ∧ G 0 3 = scalar 0 ∧ G 3 3 = verticalJet c s z := by
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  simp [metricJet, sphere, basisDir, cross3, dot3, axisCorrection, scalar,
    reciprocal, jet_add, jet_mul, jet_sub, add, sub, mul, verticalJet, hden]
  repeat' constructor <;> field_simp [h3] <;> grind only [h.sin_sq, h.cos_sq]

local macro "check_raw" h:ident "," c:ident "," z:ident : tactic =>
  `(tactic|
    (have h3 : $z+3 ≠ (0:ℝ) := (add_pos (GenericAngle.pos $h) (by norm_num : (0:ℝ)<3)).ne'
     have hden : 4-$c*$c = $z+3 := by nlinarith only [(GenericAngle.cos_sq $h)]
     obtain ⟨g02,g22,_,_,g33⟩ := metricEntries $h
     simp only [rawDiagonal, diagonalCorrection, g02, g22, g33]
     simp [channelA, channelB, verticalJet, firstGamma, firstTensor, Fin.sum_univ_succ,
       cometric, sphere, basisDir, cross3, dot3, axisCorrection, scalar, reciprocal,
       jet_add, jet_mul, jet_sub, add, sub, mul, hden]
     field_simp [h3]
     grind only [(GenericAngle.sin_sq $h), (GenericAngle.cos_sq $h)]))

set_option maxHeartbeats 2600000 in
theorem channelA_raw {c s z : ℝ} (h : GenericAngle c s z) :
    rawDiagonal .A c s = (channelA c s z).raw := by check_raw h,c,z

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem channelB_raw {c s z : ℝ} (h : GenericAngle c s z) :
    rawDiagonal .B c s = (channelB c s z).raw := by check_raw h,c,z

end Petersen.Certificate.BackgroundJets
