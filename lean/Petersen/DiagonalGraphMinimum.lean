import Petersen.CertificateDiagonalMeans
import Petersen.CertificateDiagonalSymmetry
import Petersen.CurvatureGraphMinimum

/-! # Reduced curvature on the true minimizing graph for the A and B tests -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Filter Topology Metric PowerSeries
open scoped ContDiff

def diagonalGraph (a : DiagonalAxis) (c s : ℝ) := curvatureGraph (diagonalCurvature a c s)

private def diagonalGerms {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) : CurvatureGerms := fun i j k l=>
  ⟨fun q=>diagonalCurvature a c s q i j k l,by
    obtain ⟨f,hf,he⟩ := diagonal_curvature_extension h a i j k l
    exact hf.contDiffAt.congr_of_eventuallyEq he.symm⟩

theorem diagonalGraph_objective {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (w : Vec) :
    4*(iteratedDeriv 2 (fun q=>diagonalGraph a c s q (q • w)) 0/2)=
      objective (background c z) (diagonalDisplacement a c s z) w := by
  have hc : c^2+s^2=1 := by linarith [h.cos_sq,h.sin_sq]
  have hs := normalizedDiagMetric_symmetric hc a
  have hsR (i j k l) : diagonalCurvatureSeries h a i j k l = diagonalCurvatureSeries h a k l i j := by
    apply congrArg taylor
    apply Subtype.ext
    funext q
    exact metricCurvature_pair hs q i j k l
  have he (n : ℕ) : coeff n (movingContraction (diagonalCurvatureSeries h a) w) =
      iteratedDeriv n (fun q=>diagonalGraph a c s q (q • w)) 0/n.factorial := by
    apply coeff_movingContraction (diagonalGerms h a)
    · intro k l
      apply Subtype.ext
      funext q
      exact metricCurvature_swap_left hs q 3 2 k l
    · intro i j
      apply Subtype.ext
      funext q
      exact metricCurvature_swap_right (F:=normalizedDiagMetric a c s) q i j 3 2
  rw [← show ((2:ℕ).factorial:ℝ)=2 by norm_num,← he 2,moving_objective _ hsR _ (diagonalDisplacement a c s z).displacement]
  have hm : movingMatrix (diagonalCurvatureSeries h a)=background c z := by
    rw [← graphMatrix_eq h]
    funext i j
    simp only [movingMatrix,component,diagonal_curvature_zero,graphMatrix]
  have hl : movingLinear (diagonalCurvatureSeries h a)=(diagonalDisplacement a c s z).linearTerm :=
    diagonal_curvature_graph_linear h a
  have hr : component (diagonalCurvatureSeries h a) 2 0 2 0 2=(diagonalDisplacement a c s z).raw :=
    diagonal_curvature_graph_raw h a
  rw [hm,hl,hr]

theorem diagonalGraph_extension {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) :
    ∃ u : ℝ × Vec → ℝ, ContDiff ℝ ∞ u ∧ ∀ᶠ q in 𝓝 (0:ℝ),∀ v,u (q,v)=diagonalGraph a c s q v :=
  curvatureGraph_extension (fun i j k l=>diagonal_curvature_extension h a i j k l)

def diagonalPhase (a : DiagonalAxis) (z : ℝ) : ℝ := match a with | .A => Coefficients.faa z | .B => Coefficients.fbb z

theorem diagonal_minimum {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) :
    ∃ (φ : ℝ → Vec) (r : ℝ), 0 < r ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
      (∀ᶠ q in 𝓝 0, φ q ∈ ball 0 r ∧ IsMinOn (diagonalGraph a c s q) (closedBall 0 r) (φ q)) ∧
      deriv φ 0 = (diagonalDisplacement a c s z).displacement ∧
      4*(iteratedDeriv 2 (fun q=>diagonalGraph a c s q (φ q)) 0/2)=diagonalPhase a z := by
  have he (v : Vec) : diagonalGraph a c s 0 v =
      rayCurvature .x c s 0 ![1,v 0,0,v 1] ![0,v 2,1,v 3] := by
    have hi (i j k l) : diagonalCurvature a c s 0 i j k l=riemann c s i j k l := by
      simpa only [coeff_diagonalCurvatureSeries,coeffAt_zero] using diagonal_curvature_zero h a i j k l
    simp only [diagonalGraph,curvatureGraph,rayCurvature,hi,rayRiemann_initial h]
  have h0 : diagonalGraph a c s 0 0=0 := (he 0).trans (graph_background_zero h .x)
  have hp : Stationary (background c z) (diagonalDisplacement a c s z) := by
    cases a
    · exact channelA_stationary h
    · exact channelB_stationary h
  have htwo : second (diagonalDisplacement a c s z)=diagonalPhase a z := by
    cases a
    · exact channelA_second h
    · exact channelB_second h
  obtain ⟨φ,r,hr,hφ,hsm,hm,hd,h₂,_⟩ :=
    curvatureGraph_minimum h (diagonalGraph a c s) (diagonalDisplacement a c s z) (diagonalGraph_extension h a)
      h0 (fun v=>(graph_background_lower h .x v).trans_eq (he v).symm) hp (diagonalGraph_objective h a)
  exact ⟨φ,r,hr,hφ,hsm,hm,hd,h₂.trans htwo⟩

end Petersen.Certificate.BackgroundJets
