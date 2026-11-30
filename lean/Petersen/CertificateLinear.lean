import Petersen.CertificatePerturbationJets

/-! # Linear graph displacement terms in Appendix A.2 -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

private theorem jet_add (v w : Jet₂) : v+w = v.add w := rfl
private theorem jet_mul (v w : Jet₂) : v*w = v.mul w := rfl
private theorem jet_sub (v w : Jet₂) : v-w = v.sub w := rfl

local macro "reduce_linear_entry" h:ident "," c:ident "," z:ident : tactic =>
  `(tactic|
    (have h3 : $z+3 ≠ (0:ℝ) := by exact (add_pos (GenericAngle.pos $h) (by norm_num : (0:ℝ)<3)).ne'
     have hden : 4-$c*$c = $z+3 := by nlinarith only [(GenericAngle.cos_sq $h)]
     simp [linearGraph, graphPairs, channelA, channelB, axisX, axisY,
       riemannFirst, firstDD, firstGamma, firstTensor, Fin.sum_univ_succ, cometric,
       gamma, dMetric, metricJet, sphere, basisDir, cross3, dot3, axisCorrection,
       scalar, reciprocal, jet_add, jet_mul, jet_sub, add, sub, mul, hden]
     field_simp [h3]
     grind only [(GenericAngle.sin_sq $h), (GenericAngle.cos_sq $h)]))

set_option maxHeartbeats 7000000 in
theorem channelA_linear {c s z : ℝ} (h : GenericAngle c s z) (I₁ : Fin 4 → Vec) :
    linearGraph .A c s I₁ = (channelA c s z).linearTerm := by
  funext i
  fin_cases i <;> reduce_linear_entry h, c, z

set_option maxHeartbeats 7000000 in
theorem channelB_linear {c s z : ℝ} (h : GenericAngle c s z) (I₁ : Fin 4 → Vec) :
    linearGraph .B c s I₁ = (channelB c s z).linearTerm := by
  funext i
  fin_cases i <;> reduce_linear_entry h, c, z

set_option maxHeartbeats 7000000 in
theorem axisX_linear {c s z : ℝ} (h : GenericAngle c s z) (I₁ : Fin 4 → Vec) :
    linearGraph .axisX c s I₁ = (axisX c s z).linearTerm := by
  funext i
  fin_cases i <;> reduce_linear_entry h, c, z

set_option maxHeartbeats 7000000 in
theorem axisY_linear {c s z : ℝ} (h : GenericAngle c s z) (I₁ : Fin 4 → Vec) :
    linearGraph .axisY c s I₁ = (axisY c z).linearTerm := by
  funext i
  fin_cases i <;> reduce_linear_entry h, c, z

end Petersen.Certificate.BackgroundJets
