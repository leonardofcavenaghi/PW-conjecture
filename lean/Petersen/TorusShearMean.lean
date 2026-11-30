import Petersen.TorusFourierCoefficients
import Petersen.CoefficientIntegrals

/-! # Changing between the two physical longitudes and simultaneous/relative phase -/

noncomputable section
namespace Petersen.Fourier
open Filter Topology MeasureTheory Set Real

private theorem interval_swap {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (0:ℝ)..period, ∫ y in (0:ℝ)..period, f (x,y)) =
    ∫ y in (0:ℝ)..period, ∫ x in (0:ℝ)..period, f (x,y) := by
  have hpos : 0≤period := by positivity
  simp_rw [intervalIntegral.integral_of_le hpos]
  have hi : Integrable f ((volume.restrict (Ioc 0 period)).prod (volume.restrict (Ioc 0 period))) := by
    rw [Measure.prod_restrict]
    apply (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  exact integral_integral_swap (f:=fun x y => f (x,y)) hi

/-- A change to relative longitude in the second coordinate preserves the
normalized torus mean. Only periodicity in that coordinate is required. -/
theorem angularMean_shear {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ x,Function.Periodic (fun y => f (x,y)) period) :
    angularMean f=Coefficients.angularMean (fun δ => Coefficients.angularMean (fun θ => f (θ,θ+δ))) := by
  let H := fun z : ℝ × ℝ => f (z.1,z.1+z.2)
  have hH : Continuous H := hf.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd))
  have he (x : ℝ) : (∫ y in (0:ℝ)..period, H (x,y))=∫ y in (0:ℝ)..period,f (x,y) := by
    change (∫ y in (0:ℝ)..period,(fun z => f (x,z)) (x+y))=_
    rw [intervalIntegral.integral_comp_add_left (fun z => f (x,z)) x]
    simpa only [add_zero,zero_add] using (hp x).intervalIntegral_add_eq x 0
  have hi : (∫ y in (0:ℝ)..period, ∫ x in (0:ℝ)..period, f (x,y)) =
      ∫ δ in (0:ℝ)..period, ∫ θ in (0:ℝ)..period,H (θ,δ) := by
    rw [←interval_swap hf,←interval_swap hH]
    exact intervalIntegral.integral_congr (fun x _ => (he x).symm)
  unfold angularMean Coefficients.angularMean
  simp only [intervalIntegral.integral_div]
  change period⁻¹ ^ 2 * _ = ((∫ δ in (0:ℝ)..period, ∫ θ in (0:ℝ)..period,H (θ,δ))/period)/period
  rw [hi]; ring

end Petersen.Fourier
