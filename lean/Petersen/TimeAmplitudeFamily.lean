import Petersen.VaryingCorrections

/-! # Genuine jointly smooth metrics with varying Cheeger time and amplitudes -/

noncomputable section
namespace Petersen.MetricFamily
open Manifold Perturbation GaugeComparison Filter Topology Set Metric
open scoped ContDiff Matrix
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100
set_option maxHeartbeats 1500000
local notation "V" => Background.Vec
abbrev TimeAmplitudes := ℝ × AmplitudeSpace

/-- Logarithmic time gives a smooth parameter through any positive Cheeger time. -/
def cheegerTime (t₀ : ℝ) (v : TimeAmplitudes) := t₀*Real.exp v.1

theorem cheegerTime_pos {t₀ : ℝ} (ht₀ : 0<t₀) (v : TimeAmplitudes) : 0<cheegerTime t₀ v :=
  mul_pos ht₀ (Real.exp_pos _)

private theorem cheegerTime_smooth (t₀ : ℝ) : ContDiff ℝ ∞ (cheegerTime t₀) :=
  contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)

/-- Around any prescribed positive Cheeger time the four amplitudes and time
are parameters of one smooth submersion family. Every sufficiently small
joint parameter realizes the manuscript's assembled form at its actual time. -/
theorem time_amplitude_deformation {t₀ : ℝ} (ht₀ : 0<t₀) {f : Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p, (f p).chi=0) :
    ∃ (g : TimeAmplitudes → TotalMetric) (b : TimeAmplitudes → BaseMetric),
      (∀ v, ProjectionSubmersion (g v) (b v)) ∧ CompactPlanes.ChartsRegular g ∧
      (∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht₀).inner p X Y) ∧
      ∀ᶠ v in 𝓝 0, ∀ p X Y, (g v).inner p X Y =
        assembled (cheegerTime_pos ht₀ v) (amplitudes v.2) f 1 p X Y := by
  have hF : SmoothCorrectionValues (𝓘(ℝ,TimeAmplitudes).prod totalModel)
      (fun p : TimeAmplitudes × Total => f p.2) := hf.along contMDiff_snd
  obtain ⟨g,b,hp,hr,hbg,he⟩ := varying_corrections_deformation (F:=fun _ => f)
    (cheegerTime_pos ht₀) (cheegerTime_smooth t₀) contDiff_snd hF rfl hχ
  exact ⟨g,b,hp,hr,by simpa [cheegerTime] using hbg,he⟩

end Petersen.MetricFamily
