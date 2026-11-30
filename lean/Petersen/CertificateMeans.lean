import Petersen.CertificateDiagonal
import Petersen.CertificateLinear
import Petersen.CoefficientIntegrals

/-! # From the chart-jet calculation to the two positive angular means

At generic angles these are the values at the unique stationary displacement
of the graph-plane quadratic in Appendix A.2. For the integral the values
assigned at multiples of π are immaterial. -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets

open Petersen.Coefficients MeasureTheory Real

/-- Reduced quadratic coefficient calculated from the radial metric jets,
using the displacement from the stationary-system certificate. -/
def reducedDiagonal (C : Channel) (p : PlaneVariation) (c s : ℝ) :=
  4 * rawDiagonal C c s + 2*dot (linearGraph C c s 0) p.displacement

theorem reducedA {c s z : ℝ} (h : GenericAngle c s z) :
    reducedDiagonal .A (channelA c s z) c s = faa z := by
  rw [reducedDiagonal, channelA_raw h, channelA_linear h, ← second, channelA_second h]

theorem reducedB {c s z : ℝ} (h : GenericAngle c s z) :
    reducedDiagonal .B (channelB c s z) c s = fbb z := by
  rw [reducedDiagonal, channelB_raw h, channelB_linear h, ← second, channelB_second h]

private theorem ae_generic : ∀ᵐ x : ℝ, GenericAngle (cos x) (sin x) (sin x^2) := by
  have hc := Set.countable_range (fun n : ℤ => (n:ℝ)*π)
  filter_upwards [hc.ae_notMem volume] with x hx
  refine ⟨rfl, Real.cos_sq' x, sq_pos_of_ne_zero ?_⟩
  exact fun h => hx (Real.sin_eq_zero_iff.mp h)

theorem computed_means :
    angularMean (fun x => reducedDiagonal .A (channelA (cos x) (sin x) (sin x^2)) (cos x) (sin x)) =
      meanAA ∧
    angularMean (fun x => reducedDiagonal .B (channelB (cos x) (sin x) (sin x^2)) (cos x) (sin x)) =
      meanBB := by
  constructor
  · rw [← angularMean_faa]
    unfold angularMean
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_generic] with x h _ using reducedA h
  · rw [← angularMean_fbb]
    unfold angularMean
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_generic] with x h _ using reducedB h

end Petersen.Certificate.BackgroundJets
