import Petersen.NearbySectionalMinimum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Smooth time and phase representatives of the actual reduced jets -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily

theorem chartsRegular_comp {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {g : A → TotalMetric} (hg : ChartsRegular g)
    {f : B → A} (hf : ContDiff ℝ ∞ f) : ChartsRegular (g ∘ f) := by
  intro r hr
  obtain ⟨G,hG,he⟩ := hg r hr
  exact ⟨fun p => G (f p.1,p.2),hG.comp ((hf.comp contDiff_fst).prodMk contDiff_snd),fun s => he (f s)⟩

/-- A single smooth two-variable function represents each fixed-direction
amplitude jet at all nearby phases and positive Cheeger times. The scalar
time coordinate is logarithmic about the specified positive time. No phase
is removed from the neighborhood. -/
theorem smooth_timed_phase_profile {t₀ : ℝ} (ht₀ : 0<t₀) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0)
    (S : Orthogonal) (θ₀ : ℝ) (v : AmplitudeSpace) :
    ∃ H : ℕ → ℝ × ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (H n)) ∧
      ∀ᶠ y : ℝ × ℝ in 𝓝 (0,θ₀),
        let ht := mul_pos ht₀ (Real.exp_pos y.1)
        ∃ (g : ℝ → TotalMetric) (M : SectionalMinimum ht g S (Real.cos y.2) (Real.sin y.2)),
          ChartsRegular g ∧
          (∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y=assembled ht (amplitudes v) f q p X Y) ∧
          ∀ n, partialTime n M.value (0,centralFlag (Real.cos y.2) (Real.sin y.2))=H n y := by
  obtain ⟨g,b,_,hreg,he,hmin⟩ := timed_amplitude_minima ht₀ hf hχ
  let C := Real.cos θ₀
  let D := Real.sin θ₀
  obtain ⟨M⟩ := hmin S C D (Real.cos_sq_add_sin_sq _)
  let W : SliceParameters TimeAmplitudes := (((0:ℝ),v),0)
  let δ := fun y : ℝ × ℝ => (((y.1,(0:AmplitudeSpace)):TimeAmplitudes),Real.cos y.2,Real.sin y.2)
  let X := fun y : ℝ × ℝ => (((y.1,(0:AmplitudeSpace)):TimeAmplitudes),centralFlag (Real.cos y.2) (Real.sin y.2))
  let H := fun n y => iteratedDeriv n (fun q : ℝ => M.value (X y+q • W)) 0
  have hX : ContDiff ℝ ∞ X := by dsimp [X,centralFlag]; fun_prop
  have hδ : Continuous δ := by dsimp [δ]; fun_prop
  have hδt : Tendsto δ (𝓝 (0,θ₀)) (𝓝 (0,C,D)) := hδ.tendsto _
  have htend : Tendsto (fun y : ℝ × ℝ => (y.1,(0:AmplitudeSpace))) (𝓝 (0,θ₀)) (𝓝 0) :=
    (continuous_fst.prodMk continuous_const).tendsto _
  refine ⟨H,fun n => (M.jet_smooth n W).comp hX,?_⟩
  filter_upwards [hδt.eventually M.recenter_phase,htend.eventually he.eventually_nhds] with y hM hlocal
  let t := t₀*Real.exp y.1
  have ht : 0<t := mul_pos ht₀ (Real.exp_pos y.1)
  let γ := fun q : ℝ => ((y.1,q • v):TimeAmplitudes)
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.prodMk (contDiff_id.smul contDiff_const)
  have hγ₀ : γ 0=(y.1,0) := by simp [γ]
  have hγt : Tendsto γ (𝓝 0) (𝓝 (y.1,0)) := hγ₀ ▸ hγ.continuous.tendsto 0
  have hreal : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g (γ q)).inner p X Y=assembled ht (amplitudes v) f q p X Y := by
    filter_upwards [hγt.eventually hlocal] with q hq p X Y
    refine (hq p X Y).trans ?_
    change assembled ht (amplitudes (q • v)) f 1 p X Y=_
    rw [assembled_amplitude_smul ht v hχ,one_mul]
  have hbg (p X Y) : (g (y.1,0)).inner p X Y=(Cheeger.totalMetric ht).inner p X Y := by
    rw [←hγ₀]
    exact (hreal.self_of_nhds p X Y).trans (assembled_zero ht _ _ p X Y)
  obtain ⟨N,hN⟩ := hM (Real.cos_sq_add_sin_sq _) hbg γ hγ.contDiffAt hγ₀ (.of_forall (fun _ => rfl))
  refine ⟨g ∘ γ,N,chartsRegular_comp hreg hγ,hreal,fun n => ?_⟩
  change iteratedDeriv n (fun q => N.value (q,centralFlag (Real.cos y.2) (Real.sin y.2))) 0=_
  congr 1
  funext q
  rw [hN]
  change M.value (γ q,centralFlag (Real.cos y.2) (Real.sin y.2))=M.value (X y+q • W)
  simp [γ,X,W]

end Petersen.CompactPlanes
