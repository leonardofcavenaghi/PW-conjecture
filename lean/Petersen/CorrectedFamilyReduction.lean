import Petersen.ReducedSectionalPositivity
import Petersen.SmoothDeformation

/-! # Theorem 1.1 reduced to the signs of the corrected geometric coefficients -/

noncomputable section
namespace Petersen
open MetricFamily CompactPlanes BackgroundCurvature Filter Topology

/-- For each choice of the paper's parameters and correction functions,
the first three derivatives of the actual minimizing sectional curvature
suffice to produce the metric in Theorem 1.1. -/
theorem corrected_family_reduction {t : ℝ} (ht : 0<t) (a : Perturbation.Amplitudes)
    {f : Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f) :
    ∃ (g : ℝ → TotalMetric) (b : ℝ → BaseMetric) (hreg : ChartsRegular g)
      (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y),
      (∀ q, ProjectionSubmersion (g q) (b q)) ∧
      (∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y = assembled ht a f q p X Y) ∧
      ((∀ (S : Orthogonal) (c s : ℝ) (h : c^2+s^2=1),
        let m := (sectionalMinimum ht hreg hbg S h).value
        (∀ᶠ k in 𝓝 (centralFlag c s), k∈validFlags → partialTime 1 m (0,k)=0 ∧ 0≤partialTime 2 m (0,k)) ∧
        (partialTime 2 m (0,centralFlag c s)=0 → 0<partialTime 3 m (0,centralFlag c s))) →
        (∀ᶠ q in 𝓝[>] (0:ℝ), PositiveSectionalCurvature (g q)) ∧ ProposedMainTheorem) := by
  obtain ⟨g,b,hs,hg,hbg,hreg⟩ := smooth_deformation ht a hf
  refine ⟨g,b,hreg,hbg,hs,hg,fun H => ?_⟩
  have hpos := positive_of_sectional_jets ht hreg hbg H
  obtain ⟨q,hq⟩ := hpos.exists
  exact ⟨hpos,g q,b q,hq,hs q⟩

end Petersen
