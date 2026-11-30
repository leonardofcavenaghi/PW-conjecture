import Petersen.CertificateDiagonalPrincipal
import Petersen.CertificateDiagonalRegularity

/-! # Genuine Riemann component variations of the two diagonal tests -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Filter Topology Jet₂
open scoped ContDiff

private theorem diagonal_param_zero {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) :
    ParamJet (normalizedDiagMetric a c s) 0 (metricJet c s) := by
  constructor
  intro d i j
  simpa only [coeffAt_zero] using diagonal_chart_zero h a d i j

private theorem diagonal_param_one {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) :
    ParamJet (normalizedDiagMetric a c s) 1 (firstTensor a.channel c s) := by
  constructor
  intro d i j
  simpa only [coeffAt_one] using diagonal_chart_first h a d i j

def diagonalCurvature (a : DiagonalAxis) (c s q : ℝ) (i j k l : Fin 4) :=
  metricCurvature (normalizedDiagMetric a c s) q i j k l

def diagonalCurvatureSeries {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (i j k l : Fin 4) : PowerSeries ℝ :=
  taylor ⟨fun q=>diagonalCurvature a c s q i j k l,by
    obtain ⟨f,hf,he⟩ := diagonal_curvature_extension h a i j k l
    exact hf.contDiffAt.congr_of_eventuallyEq he.symm⟩

theorem coeff_diagonalCurvatureSeries {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (i j k l : Fin 4) (n : ℕ) :
    PowerSeries.coeff n (diagonalCurvatureSeries h a i j k l)=coeffAt n (fun q=>diagonalCurvature a c s q i j k l) :=
  taylor_coeff _ _

theorem diagonal_curvature_zero {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (i j k l : Fin 4) :
    PowerSeries.coeff 0 (diagonalCurvatureSeries h a i j k l)=riemann c s i j k l := by
  rw [coeff_diagonalCurvatureSeries]
  exact curvature_zero_of_jets h (diagonal_joint h a) (diagonal_param_zero h a) i j k l

theorem diagonal_curvature_one {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (i j k l : Fin 4) :
    PowerSeries.coeff 1 (diagonalCurvatureSeries h a i j k l)=
      riemannFirst a.channel c s (inverseVariation (normalizedDiagMetric a c s) 1) i j k l := by
  rw [coeff_diagonalCurvatureSeries]
  exact curvature_one_of_jets h (diagonal_joint h a) (diagonal_param_zero h a) a.channel (diagonal_param_one h a) i j k l

theorem diagonal_curvature_raw_two {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) :
    PowerSeries.coeff 2 (diagonalCurvatureSeries h a 0 2 0 2)=rawDiagonal a.channel c s := by
  rw [coeff_diagonalCurvatureSeries]
  change coeffAt 2 (fun q=>metricCurvature (normalizedDiagMetric a c s) q 0 2 0 2)=_
  rw [curvature_two_flat_of_jets h (diagonal_joint h a) (diagonal_param_zero h a) a.channel
    (diagonal_param_one h a) (⟨diagonal_chart_second h a⟩ : ParamJet _ 2 (diagonalTwoJet a c s)),diagonal_principal_two h]
  rfl

theorem diagonal_curvature_graph_linear {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) :
    (fun i=>2*PowerSeries.coeff 1 (diagonalCurvatureSeries h a 0 2 (graphPairs i).1 (graphPairs i).2)) =
      (diagonalDisplacement a c s z).linearTerm := by
  simp only [diagonal_curvature_one]
  cases a
  · exact channelA_linear h _
  · exact channelB_linear h _

theorem diagonal_curvature_graph_raw {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) :
    PowerSeries.coeff 2 (diagonalCurvatureSeries h a 0 2 0 2)=(diagonalDisplacement a c s z).raw := by
  rw [diagonal_curvature_raw_two]
  cases a
  · exact channelA_raw h
  · exact channelB_raw h

end Petersen.Certificate.BackgroundJets
