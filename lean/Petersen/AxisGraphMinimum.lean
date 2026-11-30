import Petersen.AxisGraphJets
import Petersen.CurvatureGraphMinimum
import Petersen.CertificateRiemannExtension

/-! # The two axial tests at the true moving minimum of curvature -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Filter Topology Metric CheegerCurvature
open scoped ContDiff

/-- At a generic phase the numerator on the four-dimensional graph chart
has a smooth representative on all parameter and graph coordinates. The
representative agrees with actual curvature on a single parameter interval
for every graph displacement. -/
theorem axialGraph_extension {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    ∃ u : ℝ × Vec → ℝ, ContDiff ℝ ∞ u ∧ ∀ᶠ q in 𝓝 (0:ℝ), ∀ v, u (q,v) = axialGraph ax c s q v := by
  exact curvatureGraph_extension (fun i j k l=>rayRiemann_extension h ax i j k l)

/-- The genuine curvature numerator on each fixed-base axial chart has a
smooth minimizing graph, and the two numbers in Appendix A are its Taylor
coefficients in the manuscript's angular basis. -/
theorem axial_minimum_jets {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    ∃ (φ : ℝ → Vec) (r : ℝ), 0 < r ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
      (∀ᶠ q in 𝓝 0, φ q ∈ ball 0 r ∧ IsMinOn (axialGraph ax c s q) (closedBall 0 r) (φ q)) ∧
      deriv φ 0 = (axisPlane ax c s z).displacement ∧
      4 * (iteratedDeriv 2 (fun q => axialGraph ax c s q (φ q)) 0 / 2) = 0 ∧
      4 * (iteratedDeriv 3 (fun q => axialGraph ax c s q (φ q)) 0 / 6) = 1/144 := by
  obtain ⟨φ,r,hr,hφ,hsm,hm,hd,h₂,hline⟩ :=
    curvatureGraph_minimum h (axialGraph ax c s) (axisPlane ax c s z) (axialGraph_extension h ax)
      (graph_background_zero h ax) (graph_background_lower h ax) (axisPlane_stationary h ax) (axialGraph_objective h ax)
  exact ⟨φ,r,hr,hφ,hsm,hm,hd,h₂.trans (axisPlane_second h ax),by
    rw [hline 3 (by decide)]
    exact (axialGraph_jets h ax).2⟩

end Petersen.Certificate.BackgroundJets
