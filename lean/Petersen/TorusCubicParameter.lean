import Petersen.TorusCubicSelection
import Petersen.PhysicalPureCubic

/-! # Choice of Cheeger time and small amplitudes for the equatorial cubic -/

noncomputable section
open Filter Topology
namespace Petersen.CompactPlanes
open MetricFamily Certificate.BackgroundJets

/-- The coefficient detected by translation at any A,B is the certified
coefficient of the pure c,d torus mean at time one. -/
theorem pureMixedMean_one (hf : SmoothCorrections uncorrected)
    (hbound : ∀ c d : ℝ, EquatorialTiltBound (t:=1) zero_lt_one (cdDirection c d) hf) :
    pureMixedMean (t:=1) zero_lt_one hf=1/144 := by
  have H (c d : ℝ) : torusCubicMean (t:=1) zero_lt_one (cubicDirections 0 0 c d) hf=c*d^2/144 :=
    torusCubic_pure_mean c d hf (hbound c d)
  norm_num [pureMixedMean,cubicDifference,H]

/-- The same irrational Cheeger time works at every amplitude scale. It can satisfy
additional open conditions at time one, including positivity of both diagonal means. -/
theorem torus_cubic_parameter (h₀ : SmoothCorrections uncorrected)
    (hbound : ∀ c d : ℝ, EquatorialTiltBound (t:=1) zero_lt_one (cdDirection c d) h₀)
    {U : Set ℝ} (hU : U∈𝓝 (1:ℝ)) :
    ∃ N : ℕ, 0<N ∧ Fourier.parameter N∈U ∧ ∃ ht : 0<Fourier.parameter N,
      ∀ {f : Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f), (∀ p,(f p).chi=0) →
      ∀ ε : ℝ, 0<ε → ∃ c d : ℝ, |c|<ε ∧ |d|<ε ∧
        Fourier.angularMean (torusCubic ht (cubicDirections 1 1 c d) hf)≠0 := by
  have hm : pureMixedMean (t:=1) zero_lt_one h₀≠0 := by rw [pureMixedMean_one h₀ hbound]; norm_num
  obtain ⟨N,hN,hU',ht,h⟩ := select_cubic_parameter h₀ hm hU
  exact ⟨N,hN,hU',ht,fun hf hχ => h hf hχ 1 1⟩

end Petersen.CompactPlanes
