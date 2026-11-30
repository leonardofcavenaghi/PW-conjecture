import Petersen.CertificateCubicJets
import Petersen.CertificateMetricRay

/-! # Vertical cometric and horizontal lift in normalized chart coordinates -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

/-- The vertical cometric is the inverse of the vertical block, through second spatial order. -/
def verticalProduct (c s : ℝ) (d : Vec) (i j : Fin 2) :=
  let C := metricJet c s d
  let V := verticalInverse c s d
  V i 0*C 2 (iVert j) + V i 1*C 3 (iVert j)

private theorem jet_add (v w : Jet₂) : v+w=v.add w := rfl
private theorem jet_mul (v w : Jet₂) : v*w=v.mul w := rfl
private theorem jet_sub (v w : Jet₂) : v-w=v.sub w := rfl

/-- The mixed block after shifting to the proposed background horizontal lift. -/
def liftedMixed (c s : ℝ) (d : Vec) (i j : Fin 2) :=
  let G := metricJet c s d
  liftedRow (liftJet c s d) G i (iVert j)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
theorem verticalProduct_eq {c s z : ℝ} (h : GenericAngle c s z) (d : Vec) (i j : Fin 2) :
    verticalProduct c s d i j = scalar (if i=j then 1 else 0) := by
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  fin_cases i <;> fin_cases j <;>
    simp [verticalProduct,verticalInverse,momenta,roundInv₂,metricJet,sphere,dot3,cross3,
      axisCorrection,scalar,reciprocal,iVert,jet_add,jet_mul,jet_sub,add,sub,mul,hden] <;>
      field_simp [h3] <;> grind only [h.sin_sq,h.cos_sq]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 12000 in
theorem liftedMixed_eq {c s z : ℝ} (h : GenericAngle c s z) (d : Vec) (i j : Fin 2) :
    liftedMixed c s d i j = scalar 0 := by
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  fin_cases i <;> fin_cases j <;>
    simp [liftedMixed,liftedRow,liftJet,momenta,roundInv₂,metricJet,sphere,dot3,cross3,
      axisCorrection,scalar,reciprocal,iVert,iBase,jet_add,jet_mul,jet_sub,add,sub,mul,hden] <;>
      field_simp [h3] <;> grind only [h.sin_sq,h.cos_sq]

end Petersen.Certificate.BackgroundJets
