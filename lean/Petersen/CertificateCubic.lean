import Petersen.CertificateAxisCurvature
import Petersen.CertificateGraphFirst
import Petersen.CertificateLinear

/-! # The reduced axis coefficients from the normalized-chart metric jets -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets

def axisPlane (ax : Axis) (c s z : ℝ) := match ax with
  | .x => axisX c s z
  | .y => axisY c z

/-- The full cubic along the linear optimal graph. The wedge has coefficients
(e_{02}, Lw, (w₀w₃-w₁w₂)e_{13}) at orders zero, one, and two. -/
def reducedAxisThird (ax : Axis) (c s z : ℝ) : ℝ :=
  let p := axisPlane ax c s z
  let w := p.displacement
  let I := firstInverse ax c s
  let L := graphPairs
  third p (thirdRaw ax c s)
    (fun i => riemannSecond ax c s 0 0 2 (L i).1 (L i).2)
    (fun i j => riemannFirst ax.channel c s I (L i).1 (L i).2 (L j).1 (L j).2)
    (riemannFirst ax.channel c s I 0 2 1 3 +
      dot w (fun i => riemann c s 1 3 (L i).1 (L i).2))

/-- The quadratic coefficient vanishes and the cubic is exactly 1/144 on
each of the two pure axial channels at every generic angle. -/
theorem reducedAxis_coefficients {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    4 * rawAxis ax c s + 2*dot (linearGraph ax.channel c s 0)
      (axisPlane ax c s z).displacement = 0 ∧
    reducedAxisThird ax c s z = 1/144 := by
  constructor
  · cases ax
    · rw [axisRaw_eq h .x, show Axis.x.channel = Channel.axisX by rfl, axisX_linear h]
      exact axisX_second h
    · rw [axisRaw_eq h .y, show Axis.y.channel = Channel.axisY by rfl, axisY_linear h]
      exact axisY_second h
  · unfold reducedAxisThird
    simp only [rawThird_eq h, mixedSecond_eq h, firstInverse_eq h, graphFirst_eq h]
    cases ax
    · have hx := axisX_third h
      simpa [axisXThird, third, axisPlane, axisX, rawThirdValue, mixedSecondValue] using hx
    · have hy := axisY_third h
      have hdet : -1/12*(c/6)-(-c/12)*(6:ℝ)⁻¹ = 0 := by ring
      simpa [axisYThird, third, axisPlane, axisY, rawThirdValue, mixedSecondValue, hdet] using hy

end Petersen.Certificate.BackgroundJets
