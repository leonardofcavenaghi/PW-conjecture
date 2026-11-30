import Petersen.SectionEightConclusion
import Petersen.PureCDTiltBound
import Petersen.CorrectedQuadraticContact
import Petersen.DiagonalNorthContact
import Petersen.DimensionCorollary

/-! # The Petersen–Wilhelm dimension counterexample on S² × S² -/

noncomputable section
open Manifold
open scoped ContDiff Matrix
namespace Petersen
open Perturbation MetricFamily DiagonalAxes CompactPlanes MixedHalfTurn GaugeComparison AngularVariation
open Certificate.BackgroundJets

/-- The exact mean in Appendix A for the pure c,d rays of the actual reduced
curvature is independent of every scalar quadratic correction. -/
theorem actual_pure_cubic_mean (c d : ℝ) {f : Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) :
    Fourier.angularMean (torusCubic (t:=1) zero_lt_one (cdDirection c d) hf)=c*d^2/144 := by
  have h₀ : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  have he : torusCubic (t:=1) zero_lt_one (cdDirection c d) hf=torusCubic (t:=1) zero_lt_one (cdDirection c d) h₀ := by
    funext x
    unfold torusCubic
    change torusJet _ (cubicDirections 0 0 c d) hf 3 x/(6*(1+2*1))=_
    rw [torusJet_pure_correction_independent (t:=1) zero_lt_one c d hf hχ h₀ 3]
    rfl
  rw [he]
  exact torusCubic_pure_mean c d h₀ (pure_cd_tilt_bound (t:=1) zero_lt_one c d h₀)

/-- Theorem 1.1. There are smooth Riemannian metrics on S² × S² and S²
such that the total space has positive sectional curvature and first projection
is a Riemannian submersion. -/
theorem petersen_wilhelm : ProposedMainTheorem := by
  apply main_of_section_six_tilt_jets
  · intro h₀ c d z
    exact pure_cd_north (t:=1) zero_lt_one c d h₀ (fun _=>rfl) z
  · intro N hN ht aa bb ab hf
    let f := correctionValues aa bb ab
    have hχ : ∀ p, (f p).chi=0 := fun _=>rfl
    have hi : ReflectionInvariant f := relative_reflection_invariant _ _ _
    have he : EquivariantCorrections f := relative_equivariant _ _ _
    obtain ⟨u,v,hu,hv,hforce⟩ := cancel_physical_forcings N hN hf he
    have hbase : ∀ z : Angle, tiltedQuadratic ht ![1,1,0,0] hf 0 z=0 := diagonal_north_zero ht hf 1 1
    refine ⟨addMixed f u v,smooth_addMixed hf hu hv,fun _=>rfl,fun _=>⟨rfl,rfl,rfl⟩,?_⟩
    change ∀ c d z, tiltedQuadratic ht ![1,1,c,d] (smooth_addMixed hf hu hv) 0 z=0 ∧
      fderiv ℝ (fun q=>tiltedQuadratic ht ![1,1,c,d] (smooth_addMixed hf hu hv) q z) 0=0
    exact corrected_quadratic_contact ht hf hχ hi hu hv hbase hforce

/-- The vertical tangent space and the base tangent space of this Riemannian
submersion both have dimension two at every point. -/
theorem petersen_wilhelm_dimension_counterexample :
    ∃ (g : TotalMetric) (b : BaseMetric), PositiveSectionalCurvature g ∧ ProjectionSubmersion g b ∧
      ∀ p : Total, Module.finrank ℝ (projDifferential p).ker=2 ∧
        Module.finrank ℝ (TangentSpace (𝓡 2) p.1)=2 ∧
        ¬ Module.finrank ℝ (projDifferential p).ker < Module.finrank ℝ (TangentSpace (𝓡 2) p.1) :=
  fiber_dimension_counterexample_of_main petersen_wilhelm

end Petersen
