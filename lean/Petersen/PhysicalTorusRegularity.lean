import Petersen.PhysicalTorusJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Joint smoothness and time continuity of the equatorial curvature coefficients -/

noncomputable section
open Filter Topology Matrix Real
open scoped ContDiff Matrix
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily HorizontalAxis
abbrev TimeLongitudes := ℝ × ℝ × ℝ

private theorem flagJet_congr {t k c s : ℝ} (he : t=k) (ht : 0<t) (hk : 0<k) (v : AmplitudeSpace)
    {f : Petersen.Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f) {R S : Orthogonal} (hR : R=S)
    (h : c^2+s^2=1) (n : ℕ) : flagJet ht v hf R h n=flagJet hk v hf S h n := by subst k; subst S; rfl

/-- The intrinsic reduced jets form a globally smooth field in the
logarithm of Cheeger time and both physical longitudes, including the
diagonal and antipodal configurations. -/
theorem torusJet_smooth {t₀ : ℝ} (ht₀ : 0<t₀) (v : AmplitudeSpace)
    {f : Petersen.Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f)
    (hχ : ∀ p,(f p).chi=0) (n : ℕ) :
    ContDiff ℝ ∞ (fun y : TimeLongitudes => torusJet (mul_pos ht₀ (exp_pos y.1)) v hf n y.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y₀
  let t₁ := t₀*exp y₀.1
  have ht₁ : 0<t₁ := mul_pos ht₀ (exp_pos _)
  let S := longitude y₀.2.1
  let d := fun y : TimeLongitudes => y.2.2-y.2.1
  let α := fun y : TimeLongitudes => y.2.1-y₀.2.1
  let τ := fun y : TimeLongitudes => y.1-y₀.1
  let F := fun y : TimeLongitudes => longitudeAxes (α y)
  let X := fun y : TimeLongitudes => (((τ y,(0:AmplitudeSpace)):TimeAmplitudes),(F y).p,(F y).b,cos (d y),sin (d y))
  let W : SliceParameters TimeAmplitudes := (((0:ℝ),v),0)
  have hX : ContDiff ℝ ∞ X := by
    have hd : ContDiff ℝ ∞ d := contDiff_snd.snd.sub contDiff_snd.fst
    have hα : ContDiff ℝ ∞ α := contDiff_snd.fst.sub contDiff_const
    have hav : ContDiff ℝ ∞ (fun y => (F y).p) := by
      apply contDiff_pi.mpr
      intro i; fin_cases i
      · exact Real.contDiff_cos.comp hα
      · exact Real.contDiff_sin.comp hα
      · exact contDiff_const
    exact ((contDiff_fst.sub contDiff_const).prodMk contDiff_const).prodMk
      (hav.prodMk (contDiff_const.prodMk ((Real.contDiff_cos.comp hd).prodMk (Real.contDiff_sin.comp hd))))
  have hX₀ : X y₀=sliceCenter (cos (d y₀)) (sin (d y₀)) := by
    simp [X,F,α,τ,longitudeAxes,sliceCenter,north,Perturbation.ez]
  have hXt : Tendsto X (𝓝 y₀) (𝓝 (sliceCenter (cos (d y₀)) (sin (d y₀)))) := hX₀ ▸ hX.continuous.tendsto y₀
  have hτt : Tendsto (fun y : TimeLongitudes => (τ y,(0:AmplitudeSpace))) (𝓝 y₀) (𝓝 0) := by
    simpa only [τ,sub_self,Prod.mk_zero_zero] using ((continuous_fst.sub (continuous_const (y:=y₀.1))).prodMk (continuous_const (y:=(0:AmplitudeSpace)))).tendsto y₀
  obtain ⟨g,_,_,hreg,he,hmin⟩ := timed_amplitude_minima ht₁ hf hχ
  obtain ⟨M⟩ := hmin S (cos (d y₀)) (sin (d y₀)) (cos_sq_add_sin_sq _)
  let H := fun y => iteratedDeriv n (fun q : ℝ => M.value (X y+q • W)) 0
  have hH : ContDiff ℝ ∞ H := (M.jet_smooth n W).comp hX
  apply hH.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hXt.eventually M.recenter_flags,hτt.eventually he.eventually_nhds] with y hnear hy
  let γ := fun q : ℝ => ((τ y,q • v):TimeAmplitudes)
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.prodMk (contDiff_id.smul contDiff_const)
  have hγ₀ : γ 0=(τ y,0) := by simp [γ]
  have hγt : Tendsto γ (𝓝 0) (𝓝 (τ y,0)) := hγ₀ ▸ hγ.continuous.tendsto 0
  have ht : 0<cheegerTime t₁ (τ y,0) := cheegerTime_pos ht₁ _
  have htime : cheegerTime t₁ (τ y,0)=t₀*exp y.1 := by
    change t₀*exp y₀.1*exp (y.1-y₀.1)=_
    rw [mul_assoc,←exp_add,add_sub_cancel]
  have hreal : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g (γ q)).inner p X Y=assembled ht (amplitudes v) f q p X Y := by
    filter_upwards [hγt.eventually hy] with q hq p X Y
    refine (hq p X Y).trans ?_
    change assembled ht (amplitudes (q • v)) f 1 p X Y=_
    rw [assembled_amplitude_smul ht v hχ,one_mul]
  have hbg (p U V) : (g (τ y,0)).inner p U V=(Cheeger.totalMetric ht).inner p U V := by
    exact (congrArg (fun Z : TimeAmplitudes => (g Z).inner p U V) hγ₀).symm.trans
      ((hreal.self_of_nhds p U V).trans (assembled_zero ht _ _ p U V))
  let hc := cos_sq_add_sin_sq (d y)
  obtain ⟨N,hN⟩ := hnear (F y) hc rfl rfl hbg γ hγ.contDiffAt hγ₀ (.of_forall (fun _ => rfl))
  have hR : (F y).rotation.trans S=longitude y.2.1 := by
    rw [show (F y).rotation.trans S=(longitude (α y)).trans (longitude y₀.2.1) from rfl,longitude_trans]
    simp [α]
  have hh : torusJet (mul_pos ht₀ (exp_pos y.1)) v hf n y.2=
      partialTime n N.value (0,centralFlag (cos (d y)) (sin (d y))) :=
    (flagJet_congr htime.symm _ ht v hf hR.symm hc n).trans (flagJet_eq ht v hf _ hc hreal N n)
  apply hh.trans
  change iteratedDeriv n (fun q => N.value (q,centralFlag (cos (d y)) (sin (d y)))) 0=_
  congr 1
  funext q
  rw [hN]
  change M.value (γ q,rotateFlags (F y) (centralFlag (cos (d y)) (sin (d y))))=M.value (X y+q • W)
  simp [γ,X,W,rotateFlags,centralFlag,north,(F y).linear_p,(F y).linear_b]

/-- Continuous dependence of the mean on an external real parameter. -/
theorem angularMean_continuous_parameter {K : TimeLongitudes → ℝ} (hc : Continuous K) :
    Continuous (fun q : ℝ => Fourier.angularMean (fun z => K (q,z))) := by
  let P := fun z : (ℝ × ℝ) × ℝ => (z.1.1,z.2,z.1.2)
  have hp : Continuous P := (continuous_fst.fst).prodMk (continuous_snd.prodMk continuous_fst.snd)
  let J := fun (w : ℝ × ℝ) (x : ℝ) => K (w.1,x,w.2)
  let I := fun (q : ℝ) (y : ℝ) => ∫ x in (0:ℝ)..Fourier.period, K (q,x,y)
  have hj : Continuous (Function.uncurry J) := hc.comp hp
  have hi : Continuous (Function.uncurry I) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=J)
      (μ:=MeasureTheory.volume) hj 0 Fourier.period
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=I) (μ:=MeasureTheory.volume) hi 0 Fourier.period)

/-- The physical torus mean of every reduced jet is continuous in the
logarithm of Cheeger time. -/
theorem torusJet_mean_continuous {t₀ : ℝ} (ht₀ : 0<t₀) (v : AmplitudeSpace)
    {f : Petersen.Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f)
    (hχ : ∀ p,(f p).chi=0) (n : ℕ) :
    Continuous (fun q : ℝ => Fourier.angularMean (torusJet (mul_pos ht₀ (exp_pos q)) v hf n)) :=
  angularMean_continuous_parameter (torusJet_smooth ht₀ v hf hχ n).continuous

/-- The same mean depends continuously on the usual positive real Cheeger time. -/
theorem torusJet_mean_continuous_time (v : AmplitudeSpace)
    {f : Petersen.Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f)
    (hχ : ∀ p,(f p).chi=0) (n : ℕ) :
    Continuous (fun t : Set.Ioi (0:ℝ) => Fourier.angularMean (torusJet t.property v hf n)) := by
  have hlog : Continuous (fun t : Set.Ioi (0:ℝ) => log (t:ℝ)) :=
    continuous_iff_continuousAt.mpr (fun t => (continuousAt_log t.property.ne').comp continuous_subtype_val.continuousAt)
  have h := (torusJet_mean_continuous (t₀:=1) zero_lt_one v hf hχ n).comp hlog
  apply h.congr
  intro t
  apply congrArg Fourier.angularMean
  funext z
  exact flagJet_congr (by rw [exp_log t.property,one_mul]) _ _ v hf rfl (cos_sq_add_sin_sq (z.2-z.1)) n

end Petersen.CompactPlanes
