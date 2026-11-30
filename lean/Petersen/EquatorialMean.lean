import Petersen.PureTorusCubic
import Petersen.TorusFourierCoefficients

/-! # The physical two-longitude integral in relative-angle coordinates -/

noncomputable section
namespace Petersen.Coefficients
open Filter MeasureTheory Set Real
open scoped Interval

private theorem mean_swap {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    angularMean (fun x => angularMean (fun y => f (x,y))) =
    angularMean (fun y => angularMean (fun x => f (x,y))) := by
  simp only [angularMean,intervalIntegral.integral_div]
  congr 2
  simp_rw [intervalIntegral.integral_of_le (show 0≤2*π by positivity)]
  have hi : Integrable f ((volume.restrict (Ioc 0 (2*π))).prod (volume.restrict (Ioc 0 (2*π)))) := by
    rw [Measure.prod_restrict]
    apply (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  exact integral_integral_swap (f:=fun x y => f (x,y)) hi

/-- For a continuous torus function, the two-longitude Fourier mean agrees with
the iterated mean in relative angle δ and simultaneous longitude θ. -/
theorem torus_mean_relative {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hy : ∀ x, Function.Periodic (fun y => f (x,y)) (2*π)) :
    Fourier.angularMean f = angularMean (fun δ => angularMean (fun θ => f (θ,θ+δ))) := by
  have phys : Fourier.angularMean f = angularMean (fun y => angularMean (fun x => f (x,y))) := by
    simp only [Fourier.angularMean,Fourier.period,angularMean,intervalIntegral.integral_div]
    ring
  have hshift (x : ℝ) : angularMean (fun δ => f (x,x+δ)) = angularMean (fun y => f (x,y)) := by
    simpa only [add_comm x] using angularMean_shift (hy x) x
  rw [phys,←mean_swap hf,←mean_swap (f:=fun p => f (p.1,p.1+p.2))
    (hf.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd)))]
  simp_rw [hshift]

/-- A continuous periodic extension of the generic cubic has the same physical
torus integral irrespective of the values used by the fixed-base chart at its
exceptional phases. -/
theorem torus_mean_of_generic {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hy : ∀ x, Function.Periodic (fun y => f (x,y)) (2*π)) {μ : ℝ}
    (hg : ∀ δ, sin δ ≠ 0 → angularMean (fun θ => f (θ,θ+δ)) = μ) :
    Fourier.angularMean f = μ := by
  rw [torus_mean_relative hf hy]
  have he : ∫ δ in (0:ℝ)..2*π, angularMean (fun θ => f (θ,θ+δ)) =
      ∫ _ in (0:ℝ)..2*π, μ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_range (fun n : ℤ => (n:ℝ)*π)).ae_notMem volume] with δ hδ _
    exact hg δ fun h => hδ (Real.sin_eq_zero_iff.mp h)
  rw [angularMean,he,intervalIntegral.integral_const]
  simp [smul_eq_mul,Real.pi_ne_zero]

end Petersen.Coefficients
