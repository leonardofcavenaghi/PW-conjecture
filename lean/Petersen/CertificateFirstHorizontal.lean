import Petersen.CertificateCubicJets

/-! # The prescribed linear perturbation on normalized horizontal chart columns -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

def firstHorizontalDifference (ax : Axis) (c s : ℝ) (d : Vec) (i j : Fin 2) :=
  let L := liftJet c s d
  let H := liftedRow L (firstTensor ax.channel c s d)
  let M := momenta c s d
  scalar (1/16)*M (iBase i) 2*M (iBase j) 2 -
    (H i (iBase j)+L j 0*H i 2+L j 1*H i 3)

private theorem jet_add (x y : Jet₂) : x+y=x.add y := rfl
private theorem jet_mul (x y : Jet₂) : x*y=x.mul y := rfl
private theorem jet_sub (x y : Jet₂) : x-y=x.sub y := rfl

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 12000 in
theorem firstHorizontalDifference_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis)
    (d : Vec) (i j : Fin 2) : firstHorizontalDifference ax c s d i j = scalar 0 := by
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  cases ax <;> fin_cases i <;> fin_cases j <;>
    simp [firstHorizontalDifference,liftedRow,liftJet,momenta,roundInv₂,firstTensor,Axis.channel,
      sphere,dot3,cross3,axisCorrection,scalar,reciprocal,iVert,iBase,jet_add,jet_mul,jet_sub,
      add,sub,mul,hden] <;> field_simp [h3] <;> grind (ringSteps := 1500000) only [h.sin_sq,h.cos_sq]

end Petersen.Certificate.BackgroundJets
