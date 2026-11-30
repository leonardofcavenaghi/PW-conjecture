import Petersen.TimedSectionalMinimum
import Petersen.TimeAmplitudeFamily

/-! # Agreement of a single reduced field with minima at nearby phases and times -/

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {t : A → ℝ} {ht : ∀ a,0<t a} {g : A → TotalMetric} {S : Orthogonal} {c s : ℝ}

theorem sliceSectional_same_time {t₁ t₂ c s : ℝ} (he : t₁=t₂) (h₁ : 0<t₁) (h₂ : 0<t₂)
    (g : TotalMetric) (R : Orthogonal) (h : c^2+s^2=1) :
    sliceSectional h₁ g R h=sliceSectional h₂ g R h := by subst t₂; rfl

/-- The global smooth representative restricts, on every nearby phase and
every deformation ray of constant Cheeger time, to a genuine local minimum
with the very same reduced value. This includes phases on either side of
the diagonal and antidiagonal. -/
theorem TimedMinimum.recenter_phase (M : TimedMinimum ht g S c s) :
    ∀ᶠ y : A × ℝ × ℝ in 𝓝 (0,c,s), y.2.1^2+y.2.2^2=1 →
      (∀ p X Y, (g y.1).inner p X Y=(Cheeger.totalMetric (ht y.1)).inner p X Y) →
      ∀ (γ : ℝ → A), ContDiffAt ℝ ∞ γ 0 → γ 0=y.1 → (∀ᶠ q in 𝓝 0, t (γ q)=t y.1) →
      ∃ N : SectionalMinimum (ht y.1) (g ∘ γ) S y.2.1 y.2.2,
        ∀ q k, N.value (q,k)=M.value (γ q,k) := by
  let P := fun y : A × ℝ × ℝ => (y.1,centralFlag y.2.1 y.2.2)
  have hP : Continuous P := by dsimp [P,centralFlag]; fun_prop
  have htend : Tendsto P (𝓝 (0,c,s)) (𝓝 (sliceCenter c s)) := hP.tendsto _
  filter_upwards [htend.eventually M.realizes.eventually_nhds,htend.eventually M.background_optimizer] with y hy hopt hvalid hbg γ hγ hγ₀ htime
  let B := fun a : ℝ × SliceFlags => (γ a.1,a.2)
  let a₀ := ((0:ℝ),centralFlag y.2.1 y.2.2)
  have hB : ContDiffAt ℝ ∞ B a₀ := (hγ.comp a₀ contDiffAt_fst).prodMk contDiffAt_snd
  have hB₀ : B a₀=P y := Prod.ext hγ₀ rfl
  have hBt : Tendsto B (𝓝 a₀) (𝓝 (P y)) := hB₀ ▸ hB.continuousAt.tendsto
  have hv : (P y).2∈validFlags := ⟨originAxes,rfl,rfl,hvalid⟩
  refine ⟨⟨M.value ∘ B,M.optimizer ∘ B,M.radius,M.radius_pos,(congrArg M.optimizer hB₀).trans (hopt hv hbg),
    M.value_smooth.contDiffAt.comp a₀ hB,M.optimizer_smooth.contDiffAt.comp a₀ hB,?_⟩,fun _ _ => rfl⟩
  filter_upwards [hBt.eventually hy,continuous_fst.continuousAt.tendsto.eventually htime] with a ha hτ
  refine ⟨ha.1,fun F h hp hb => ?_⟩
  obtain ⟨hv,hm⟩ := ha.2 F h hp hb
  have he := sliceSectional_same_time hτ (ht (γ a.1)) (ht y.1) (g (γ a.1)) (F.rotation.trans S) h
  exact ⟨hv.trans (congrFun he _),he ▸ hm⟩

/-- Time, amplitude and both angles belong to a single smooth sectional
minimum chart near each phase. The local representative uses the half-cometric
of its actual Cheeger time also away from the central time. -/
theorem timed_amplitude_minima {t₀ : ℝ} (ht₀ : 0<t₀) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p, (f p).chi=0) :
    ∃ (g : TimeAmplitudes → TotalMetric) (b : TimeAmplitudes → BaseMetric),
      (∀ a, ProjectionSubmersion (g a) (b a)) ∧ ChartsRegular g ∧
      (∀ᶠ v in 𝓝 0, ∀ p X Y, (g v).inner p X Y =
        assembled (cheegerTime_pos ht₀ v) (amplitudes v.2) f 1 p X Y) ∧
      ∀ (S : Orthogonal) (c s : ℝ), c^2+s^2=1 → Nonempty (TimedMinimum (cheegerTime_pos ht₀) g S c s) := by
  obtain ⟨g,b,hp,hr,hbg,he⟩ := time_amplitude_deformation ht₀ hf hχ
  refine ⟨g,b,hp,hr,he,fun S c s h => timedMinimum_exists (cheegerTime_pos ht₀) ?_ hr ?_ S h⟩
  · exact contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst)
  · simpa only [cheegerTime,Prod.fst_zero,Real.exp_zero,mul_one] using hbg

end Petersen.CompactPlanes
