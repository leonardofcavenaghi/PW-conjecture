import Petersen.CertificateRawThird
import Petersen.CertificateFlatSymbols
import Petersen.CertificateMixedPrincipal

/-! # Axis curvature components through third order -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

/-- Second Taylor coefficient of the mixed curvature components, with the
second inverse-metric coefficient supplied as an argument. -/
def riemannSecond (ax : Axis) (c s : ℝ) (I₂ : Fin 4 → Vec) (i j k l : Fin 4) :=
  let G := gamma c s
  let H := firstGamma ax.channel c s
  let K := gammaSecond ax c s
  let I₁ := firstInverse ax c s
  principalSecond ax c s i j k l +
    ∑ a, ∑ b, (I₂ a b*(G i l a*G j k b-G i k a*G j l b) +
      I₁ a b*(H i l a*G j k b+G i l a*H j k b-H i k a*G j l b-G i k a*H j l b) +
      cometric c s a b*(K i l a*G j k b+H i l a*H j k b+G i l a*K j k b-
        K i k a*G j l b-H i k a*H j l b-G i k a*K j l b))

def mixedSecondValue (ax : Axis) (c s z : ℝ) : Vec := match ax with
  | .x => ![-c*s*(5*z + 27)/(1728*(z + 3)^2),
      -s*(9*z - 29)/(576*(z + 3)^2),
      c*s*(2*z + 9)/(432*(z + 3)^2),
      s*(9*z - 29)/(576*(z + 3)^2)]
  | .y => ![-(5*z^2 + 9*z - 42)/(1728*(z + 3)^2),
      c*(8*z + 3)/(432*(z + 3)^2),
      (5*z^2 + 15*z - 24)/(1728*(z + 3)^2),
      -c*(19*z + 15)/(864*(z + 3)^2)]


set_option maxHeartbeats 11000000 in
set_option maxRecDepth 8192 in
theorem mixedSecond_eq {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (I₂ : Fin 4 → Vec)
    (i : Fin 4) : riemannSecond ax c s I₂ 0 2 (graphPairs i).1 (graphPairs i).2 =
      mixedSecondValue ax c s z i := by
  have k00 (b) : gammaSecond ax c s 0 0 b = _ := gammaTwo_eq h ax 0 b
  have k02 (b) : gammaSecond ax c s 0 2 b = _ := gammaTwo_eq h ax 1 b
  have k22 (b) : gammaSecond ax c s 2 2 b = _ := gammaTwo_eq h ax 2 b
  have g00 (b) : gamma c s 0 0 b = 0 := gamma_angular h 0 0 b
  have g02 (b) : gamma c s 0 2 b = 0 := gamma_angular h 0 1 b
  have g20 (b) : gamma c s 2 0 b = 0 := gamma_angular h 1 0 b
  have g22 (b) : gamma c s 2 2 b = 0 := gamma_angular h 1 1 b
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  simp only [riemannSecond, mixedPrincipal_eq h, firstInverse_eq h]
  cases ax <;> fin_cases i <;>
    simp [graphPairs, Fin.sum_univ_succ, g00, g02, g20, g22, k00, k02, k22, gammaTwo_reversed h] <;>
    simp [mixedSecondValue, invOne, gammaTwoTT, mixedPrincipal, Axis.channel,
      firstGamma, firstTensor, cometric, gamma, dMetric, metricJet, sphere, basisDir,
      cross3, dot3, axisCorrection, scalar, reciprocal,
      (show ∀ v w : Jet₂, v+w=v.add w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v*w=v.mul w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v-w=v.sub w from fun _ _=>rfl), add, sub, mul, hden] <;>
      field_simp [h3] <;> grind only [h.sin_sq,h.cos_sq]

end Petersen.Certificate.BackgroundJets
