import Petersen.CertificateDiagonalCurvature

/-! # The two exact angular means computed from actual curvature derivatives -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Coefficients MeasureTheory Real

/-- Evaluation of the second variation at the certified stationary
displacement, with both coefficients obtained by differentiating the real
Riemann tensor of the normalized Schur test. -/
def diagonalCurvatureSecond (a : DiagonalAxis) (c s z : ℝ) : ℝ :=
  4*coeffAt 2 (fun q=>diagonalCurvature a c s q 0 2 0 2)+
    2*dot (fun i=>2*coeffAt 1 (fun q=>diagonalCurvature a c s q 0 2 (graphPairs i).1 (graphPairs i).2))
      (diagonalDisplacement a c s z).displacement

theorem diagonalCurvatureSecond_eq {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) :
    diagonalCurvatureSecond a c s z=match a with | .A => faa z | .B => fbb z := by
  unfold diagonalCurvatureSecond
  simp only [← coeff_diagonalCurvatureSeries h,diagonal_curvature_graph_raw h,diagonal_curvature_graph_linear h]
  cases a
  · exact channelA_second h
  · exact channelB_second h

/-- The exceptional aligned and antipodal phases are a null set in the
angular integral, so no fixed-point Hessian is required at these points. -/
theorem diagonalCurvatureSecond_means :
    angularMean (fun x=>diagonalCurvatureSecond .A (cos x) (sin x) (sin x^2))=meanAA ∧
    angularMean (fun x=>diagonalCurvatureSecond .B (cos x) (sin x) (sin x^2))=meanBB := by
  have hae : ∀ᵐ x : ℝ,GenericAngle (cos x) (sin x) (sin x^2) := by
    filter_upwards [(Set.countable_range (fun n : ℤ=>(n:ℝ)*π)).ae_notMem volume] with x hx
    exact ⟨rfl,Real.cos_sq' x,sq_pos_of_ne_zero (fun he=>hx (Real.sin_eq_zero_iff.mp he))⟩
  constructor
  · rw [← angularMean_faa]
    unfold angularMean
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with x h _ using diagonalCurvatureSecond_eq h .A
  · rw [← angularMean_fbb]
    unfold angularMean
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae] with x h _ using diagonalCurvatureSecond_eq h .B

end Petersen.Certificate.BackgroundJets
