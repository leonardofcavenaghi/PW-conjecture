import Petersen.CertificateInverseTable

/-! # The first perturbation of curvature on pairs of linear graph bivectors -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem graphFirst_eq {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j : Fin 4) :
    riemannFirst ax.channel c s (invOne ax c s z)
      (graphPairs i).1 (graphPairs i).2 (graphPairs j).1 (graphPairs j).2 =
      firstOnGraph c z i j := by
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  cases ax <;> fin_cases i <;> fin_cases j <;>
    simp [riemannFirst, invOne, Axis.channel, firstOnGraph, symmetricMatrix, graphPairs,
      firstDD, firstGamma, firstTensor, Fin.sum_univ_succ, cometric, gamma, dMetric,
      metricJet, sphere, basisDir, cross3, dot3, axisCorrection, scalar, reciprocal,
      (show ∀ v w : Jet₂, v+w = v.add w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v*w = v.mul w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v-w = v.sub w from fun _ _=>rfl), add, sub, mul, hden] <;>
      field_simp [h3] <;> grind only [h.sin_sq,h.cos_sq]

end Petersen.Certificate.BackgroundJets
