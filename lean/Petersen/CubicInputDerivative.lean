import Petersen.CubicCorrectionFamily
import Petersen.CubicPath
import Petersen.TimedPhaseProfile

/-! # The independent cubic input differentiates to the prescribed vertical tensor -/

noncomputable section
namespace Petersen.MetricFamily
open Perturbation Manifold Filter Topology GaugeComparison CompactPlanes Background
open scoped ContDiff Matrix

theorem inner_smooth_parameters {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : A → TotalMetric} (hg : ChartsRegular g) (p : Petersen.Total) (X Y : E₄) :
    ContDiff ℝ ∞ (fun u => (g u).inner p X Y) := by
  obtain ⟨_,B,_,_,hB,hU,hpair⟩ := ambient_germs hg p
  have e (q : A) := (hpair p (mem_of_mem_nhds hU) q X Y).2
  rw [←funext e]
  exact hB.comp (contDiff_id.prodMk contDiff_const)

/-- The exact cubic difference of the two Schur metrics identifies the
first variation of the extra independent scalar input, pointwise as a tensor. -/
theorem cubic_input_deriv {g : ℝ × ℝ → TotalMetric} (hg : ChartsRegular g) {t : ℝ} (ht : 0<t)
    (v : AmplitudeSpace) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (he : RealizesCubicPaths g ht v f) (p : Petersen.Total) (X Y : E₄) :
    deriv (fun r : ℝ => (g (0,r)).inner p X Y) 0 =
      third (Cheeger.ambientPoint p) ht (f p) (Cheeger.ambientD p X) (Cheeger.ambientD p Y) := by
  let f₀ := withChi f (fun _ => 0)
  have h₀ : SmoothCorrections f₀ := smooth_withChi hf contMDiff_const
  have hf' : withChi f₀ (fun p => (f p).chi)=f := by funext p; rfl
  have hc := (assembled_cubic_correction ht (amplitudes v) h₀ hf.chi p X Y).2
  rw [hf'] at hc
  have e₁ : (fun s : ℝ => (g (s,s^3)).inner p X Y) =ᶠ[𝓝 0]
      fun s => assembled ht (amplitudes v) f s p X Y := he.mono fun s hs => (hs p X Y).1
  have e₀ : (fun s : ℝ => (g (s,0)).inner p X Y) =ᶠ[𝓝 0]
      fun s => assembled ht (amplitudes v) f₀ s p X Y := he.mono fun s hs => (hs p X Y).2
  have h := (cubic_path_jet ((inner_smooth_parameters hg p X Y).contDiffAt.of_le (by decide))).2.2
  rw [←h,e₁.iteratedDeriv_eq 3,e₀.iteratedDeriv_eq 3,hc]
  simp [f₀,withChi,third,smul_eq_mul]

end Petersen.MetricFamily
