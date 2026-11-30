import Petersen.VaryingCorrections
import Petersen.CubicMetricCorrection

/-! # One smooth family realizes the corrected and uncorrected cubic curves -/

noncomputable section
namespace Petersen.MetricFamily
open Perturbation Manifold Filter Topology GaugeComparison
open scoped ContDiff Matrix

/-- Scaling the four amplitudes and scaling χ by the cube of the same
factor is exactly equivalent to scaling the deformation variable. -/
theorem assembled_weighted_smul {t : ℝ} (ht : 0<t) (v : AmplitudeSpace)
    (f : Total → CorrectionValues) (r : ℝ) (p : Total) (X Y : E₄) :
    assembled ht (amplitudes (r • v)) (withChi f (fun p => r^3*(f p).chi)) 1 p X Y =
      assembled ht (amplitudes v) f r p X Y := by
  let F := withChi f (fun p => r^3*(f p).chi)
  have he (x y : E₄) : prescribed ht (amplitudes (r • v)) F 1 p x y =
      prescribed ht (amplitudes v) f r p x y := by
    have h₂ (U V : Background.Total) :
        second (Cheeger.ambientPoint p) ht (amplitudes v) (F p) U V =
        second (Cheeger.ambientPoint p) ht (amplitudes v) (f p) U V := rfl
    simp only [prescribed,first_amplitude_smul,second_amplitude_smul,h₂,one_pow,one_mul]
    simp only [third,F,withChi,LinearMap.smul_apply,smul_eq_mul]
    ring
  have hb : baseBlock t (amplitudes (r • v)) 1 p.1 = baseBlock t (amplitudes v) r p.1 := by
    ext i j
    simp only [baseBlock,Matrix.of_apply,amplitudes,Pi.smul_apply,smul_eq_mul,base]
    ring
  have hm : mixedBlock ht (amplitudes (r • v)) F 1 p = mixedBlock ht (amplitudes v) f r p :=
    Matrix.ext fun i j => he _ _
  have hv : verticalBlock ht (amplitudes (r • v)) F 1 p = verticalBlock ht (amplitudes v) f r p :=
    Matrix.ext fun i j => he _ _
  change assembled ht _ F 1 p X Y = _
  simp only [assembled,hb,hm,hv]

/-- Exact agreement of both one-parameter curves with the manuscript family. -/
def RealizesCubicPaths (g : ℝ × ℝ → TotalMetric) {t : ℝ} (ht : 0<t) (v : AmplitudeSpace)
    (f : Total → CorrectionValues) : Prop :=
  ∀ᶠ s : ℝ in 𝓝 0, ∀ p X Y,
    (g (s,s^3)).inner p X Y=assembled ht (amplitudes v) f s p X Y ∧
    (g (s,0)).inner p X Y=assembled ht (amplitudes v) (withChi f (fun _ => 0)) s p X Y

/-- The parameter s applies the four ordinary amplitudes, while r applies
the cubic tensor independently. Setting r=s³ recovers the fully corrected
family, and setting r=0 recovers the same metric with χ replaced by zero. -/
theorem cubic_correction_family {t : ℝ} (ht : 0<t) (v : AmplitudeSpace)
    {f : Total → CorrectionValues} (hf : SmoothCorrections f) :
    ∃ (g : ℝ × ℝ → TotalMetric) (b : ℝ × ℝ → BaseMetric),
      (∀ u, ProjectionSubmersion (g u) (b u)) ∧ CompactPlanes.ChartsRegular g ∧
      (∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) ∧
      (∀ᶠ u in 𝓝 0, ∀ p X Y, (g u).inner p X Y =
        assembled ht (amplitudes (u.1 • v)) (withChi f (fun p => u.2*(f p).chi)) 1 p X Y) ∧
      RealizesCubicPaths g ht v f := by
  let F (u : ℝ × ℝ) := withChi f (fun p => u.2*(f p).chi)
  let I := 𝓘(ℝ,ℝ × ℝ).prod totalModel
  have hp : ContMDiff I totalModel ∞ (fun z : (ℝ × ℝ) × Total => z.2) := contMDiff_snd
  have hlin : SmoothFn I (fun z : (ℝ × ℝ) × Total => z.1.2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp contMDiff_fst
  have hF : SmoothCorrectionValues I (Function.uncurry F) :=
    ⟨hf.faa.comp hp,hf.fbb.comp hp,hf.fab.comp hp,hf.ad.comp hp,hf.bd.comp hp,
      ((ContinuousLinearMap.mul ℝ ℝ).contMDiff.comp hlin).clm_apply (hf.chi.comp hp)⟩
  obtain ⟨g,b,hp,hr,hbg,he⟩ := varying_corrections_deformation (w:=fun u : ℝ × ℝ => u.1 • v)
    (fun _ => ht) contDiff_const (contDiff_fst.smul contDiff_const) hF (zero_smul _ _)
    (fun p => zero_mul _)
  refine ⟨g,b,hp,hr,hbg,he,?_⟩
  have h3 : Tendsto (fun s : ℝ => (s,s^3)) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.prodMk (continuous_id.pow 3)).tendsto (0:ℝ)
  have h0 : Tendsto (fun s : ℝ => (s,(0:ℝ))) (𝓝 0) (𝓝 0) := (continuous_id.prodMk continuous_const).tendsto 0
  filter_upwards [h3.eventually he,h0.eventually he] with s h₃ h₀ p X Y
  constructor
  · exact (h₃ p X Y).trans (assembled_weighted_smul ht v f s p X Y)
  · have ef : F (s,0) = withChi f (fun _ => 0) := by funext p; simp [F,withChi]
    rw [h₀,ef,assembled_amplitude_smul ht v (fun _ => rfl),one_mul]

end Petersen.MetricFamily
