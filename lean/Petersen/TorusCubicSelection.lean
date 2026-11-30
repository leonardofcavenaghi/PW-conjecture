import Petersen.TorusCubicPolarization
import Petersen.CubicSelection

/-! # The mixed cubic coefficient of the physical torus mean -/

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace Petersen.CompactPlanes
open MetricFamily AngularVariation Certificate.BackgroundJets

private theorem inner_continuous (f : C(Angle,ℝ)) :
    Continuous (fun y : ℝ => ∫ x in (0:ℝ)..Fourier.period, f (x,y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun (y x : ℝ) => f (x,y)) (μ:=volume) (f.continuous.comp (continuous_snd.prodMk continuous_fst)) _ _

/-- Normalized Haar integration on continuous functions on the fundamental square. -/
def torusMeanLinear : C(Angle,ℝ) →ₗ[ℝ] ℝ where
  toFun f := Fourier.angularMean f
  map_add' f g := by
    change Fourier.period⁻¹^2 * (∫ y in (0:ℝ)..Fourier.period, ∫ x in (0:ℝ)..Fourier.period, f (x,y)+g (x,y)) = _
    have h (y : ℝ) := intervalIntegral.integral_add
      ((f.continuous.comp (continuous_id.prodMk (continuous_const (y:=y)))).intervalIntegrable (μ:=volume) 0 Fourier.period)
      ((g.continuous.comp (continuous_id.prodMk (continuous_const (y:=y)))).intervalIntegrable (μ:=volume) 0 Fourier.period)
    dsimp only [Function.comp_apply,id_eq] at h
    simp_rw [h]
    rw [intervalIntegral.integral_add ((inner_continuous f).intervalIntegrable _ _) ((inner_continuous g).intervalIntegrable _ _),mul_add]
    rfl
  map_smul' a f := by
    change Fourier.period⁻¹^2 * (∫ y in (0:ℝ)..Fourier.period, ∫ x in (0:ℝ)..Fourier.period, a * f (x,y)) = a * Fourier.angularMean f
    simp_rw [intervalIntegral.integral_const_mul]
    unfold Fourier.angularMean
    ring

/-- The mean of the actual angular numerator cubic at a prescribed amplitude. -/
def torusCubicMean {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) := Fourier.angularMean (torusCubic ht v hf)

def cubicDirections (A B c d : ℝ) : AmplitudeSpace := ![A,B,c,d]

private theorem cubicDirections_shift (A B c d : ℝ) :
    cubicDirections A B c d=cubicDirections A B 0 0 + c • cubicDirections 0 0 1 0 + d • cubicDirections 0 0 0 1 := by
  ext i
  fin_cases i <;> simp [cubicDirections]

/-- Six evaluations which extract the c d² coefficient of a translated cubic. -/
def cubicDifference (P : ℝ → ℝ → ℝ) (c d : ℝ) :=
  P c d + P c (-d) - 2*P c 0 - (P (-c) d + P (-c) (-d) - 2*P (-c) 0)

private def sectionDifference (P : ℝ → ℝ → C(Angle,ℝ)) (c d : ℝ) : C(Angle,ℝ) :=
  P c d + P c (-d) - (2:ℝ) • P c 0 - (P (-c) d + P (-c) (-d) - (2:ℝ) • P (-c) 0)

private theorem mean_sectionDifference (P : ℝ → ℝ → C(Angle,ℝ)) (c d : ℝ) :
    torusMeanLinear (sectionDifference P c d)=cubicDifference (fun a b => torusMeanLinear (P a b)) c d := by
  simp [sectionDifference,cubicDifference,map_sub,map_add,map_smul,smul_eq_mul]

/-- This finite difference only uses rays with vanishing A and B amplitudes. -/
def pureMixedMean {t : ℝ} (ht : 0<t) {f : Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f) :=
  cubicDifference (fun c d => torusCubicMean ht (cubicDirections 0 0 c d) hf) 1 1 / 4

/-- Translation in the A,B directions leaves the mixed coefficient of the integrated
actual reduced cubic unchanged. -/
theorem torusCubicMean_difference {t : ℝ} (ht : 0<t) {f : Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p, (f p).chi=0) (A B c d : ℝ) :
    cubicDifference (fun a b => torusCubicMean ht (cubicDirections A B a b) hf) c d =
      4*c*d^2*pureMixedMean ht hf := by
  let P (a b u v : ℝ) : C(Angle,ℝ) := ⟨torusCubic ht (cubicDirections a b u v) hf,
    (torusCubic_smooth ht _ hf hχ).continuous⟩
  have eqn : sectionDifference (P A B) c d=(c*d^2) • sectionDifference (P 0 0) 1 1 := by
    ext x
    obtain ⟨T,hT⟩ := torusCubic_trilinear ht hf hχ x
    let U := cubicDirections 0 0 1 0
    let V := cubicDirections 0 0 0 1
    have hed (a b u v : ℝ) : P a b u v x=CubicSelection.shiftedCubic T (cubicDirections a b 0 0) U V u v := by
      change torusCubic ht _ hf x=_
      rw [hT,cubicDirections_shift a b u v]
      rfl
    change cubicDifference (fun u v => P A B u v x) c d= (c*d^2)*cubicDifference (fun u v => P 0 0 u v x) 1 1
    simp_rw [hed]
    unfold cubicDifference
    rw [CubicSelection.shifted_mixed_difference,CubicSelection.shifted_mixed_difference]
    ring
  have he := congrArg torusMeanLinear eqn
  rw [map_smul,mean_sectionDifference,mean_sectionDifference] at he
  change cubicDifference (fun u v => torusCubicMean ht (cubicDirections A B u v) hf) c d =
    c*d^2*cubicDifference (fun u v => torusCubicMean ht (cubicDirections 0 0 u v) hf) 1 1 at he
  rw [he,pureMixedMean]
  ring

theorem torusCubicMean_small {t : ℝ} (ht : 0<t) {f : Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p, (f p).chi=0) (A B : ℝ) (hm : pureMixedMean ht hf≠0)
    {ε : ℝ} (hε : 0<ε) :
    ∃ c d : ℝ, |c|<ε ∧ |d|<ε ∧ torusCubicMean ht (cubicDirections A B c d) hf≠0 := by
  let r := ε/2
  have hr : 0<r := half_pos hε
  have hsmall : |r|<ε := by rw [abs_of_pos hr]; exact half_lt_self hε
  have hneg : |-r|<ε := by rwa [abs_neg]
  have hz : |(0:ℝ)|<ε := by simpa using hε
  by_contra! hall
  have he := torusCubicMean_difference ht hf hχ A B r r
  simp only [cubicDifference,hall r r hsmall hsmall,hall r (-r) hsmall hneg,hall r 0 hsmall hz,
    hall (-r) r hneg hsmall,hall (-r) (-r) hneg hneg,hall (-r) 0 hneg hz] at he
  exact (mul_ne_zero (by positivity : (4:ℝ)*r*r^2≠0) hm) (by linarith [he])

/-- On the pure c,d plane every scalar quadratic correction has zero prefactor. -/
theorem assembled_pure_correction_independent {t : ℝ} (ht : 0<t) (c d : ℝ)
    {f : Total → Perturbation.CorrectionValues} (hχ : ∀ p,(f p).chi=0) (q : ℝ) (p : Total)
    (X Y : TangentSpace totalModel p) :
    assembled ht (amplitudes (cubicDirections 0 0 c d)) f q p X Y=
      assembled ht (amplitudes (cubicDirections 0 0 c d)) uncorrected q p X Y := by
  have hp (U V : TangentSpace totalModel p) : prescribed ht (amplitudes (cubicDirections 0 0 c d)) f q p U V=
      prescribed ht (amplitudes (cubicDirections 0 0 c d)) uncorrected q p U V := by
    simp [prescribed,Perturbation.second,Perturbation.third,amplitudes,cubicDirections,hχ,uncorrected]
  simp only [assembled,mixedBlock,verticalBlock,hp]

theorem torusJet_pure_correction_independent {t : ℝ} (ht : 0<t) (c d : ℝ)
    {f : Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0)
    (h₀ : SmoothCorrections uncorrected) (n : ℕ) :
    torusJet ht (cubicDirections 0 0 c d) hf n=torusJet ht (cubicDirections 0 0 c d) h₀ n := by
  let v := cubicDirections 0 0 c d
  obtain ⟨g,_,_,he,hbg,hg⟩ := smooth_deformation ht (amplitudes v) hf
  have he' := he.mono (fun q hq p X Y => (hq p X Y).trans (assembled_pure_correction_independent ht c d hχ q p X Y))
  funext x
  let S := HorizontalAxis.longitude x.1
  let h := Real.cos_sq_add_sin_sq (x.2-x.1)
  let M := sectionalMinimum ht hg hbg S h
  exact (flagJet_eq ht v hf S h he M n).trans (flagJet_eq ht v h₀ S h he' M n).symm

theorem pureMixedMean_independent {t : ℝ} (ht : 0<t) {f : Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (h₀ : SmoothCorrections uncorrected) :
    pureMixedMean ht hf=pureMixedMean ht h₀ := by
  have he (c d : ℝ) : torusCubic ht (cubicDirections 0 0 c d) hf=torusCubic ht (cubicDirections 0 0 c d) h₀ := by
    funext x
    unfold torusCubic
    rw [torusJet_pure_correction_independent ht c d hf hχ h₀]
  simp only [pureMixedMean,cubicDifference,torusCubicMean,he]

theorem torusCubicMean_continuous_time (v : AmplitudeSpace) {f : Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) :
    Continuous (fun t : Set.Ioi (0:ℝ) => torusCubicMean t.property v hf) := by
  have h := torusJet_mean_continuous_time v hf hχ 3
  have hd : Continuous (fun t : Set.Ioi (0:ℝ) => 6*(1+2*(t:ℝ))) := by fun_prop
  apply (h.div hd (fun t => by have hp : 0<(t:ℝ) := t.property; positivity)).congr
  intro t
  change Fourier.angularMean (torusJet t.property v hf 3)/(6*(1+2*(t:ℝ)))=torusCubicMean t.property v hf
  simp only [torusCubicMean,torusCubic,Fourier.angularMean,div_eq_mul_inv,intervalIntegral.integral_mul_const]
  ring

theorem pureMixedMean_continuous_time {f : Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) :
    Continuous (fun t : Set.Ioi (0:ℝ) => pureMixedMean t.property hf) := by
  unfold pureMixedMean cubicDifference
  let H (a b : ℝ) := torusCubicMean_continuous_time (cubicDirections 0 0 a b) hf hχ
  exact ((((H 1 1).add (H 1 (-1))).sub (continuous_const.mul (H 1 0))).sub
    (((H (-1) 1).add (H (-1) (-1))).sub (continuous_const.mul (H (-1) 0)))).div_const 4

/-- One Cheeger parameter in any requested neighborhood of one works for every
smooth set of quadratic corrections and every amplitude scale. -/
theorem select_cubic_parameter (h₀ : SmoothCorrections uncorrected) (hm : pureMixedMean (t:=1) zero_lt_one h₀≠0)
    {U : Set ℝ} (hU : U∈𝓝 (1:ℝ)) :
    ∃ N : ℕ, 0<N ∧ Fourier.parameter N∈U ∧ ∃ ht : 0<Fourier.parameter N,
      ∀ {f : Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f), (∀ p,(f p).chi=0) →
      ∀ A B ε : ℝ, 0<ε → ∃ c d : ℝ, |c|<ε ∧ |d|<ε ∧ torusCubicMean ht (cubicDirections A B c d) hf≠0 := by
  let one : Set.Ioi (0:ℝ) := ⟨1,by norm_num⟩
  have hn : ∀ᶠ t : Set.Ioi (0:ℝ) in 𝓝 one, pureMixedMean t.property h₀≠0 :=
    (pureMixedMean_continuous_time h₀ (fun _ => rfl)).continuousAt.eventually_ne hm
  have hu : ∀ᶠ t : Set.Ioi (0:ℝ) in 𝓝 one, (t:ℝ)∈U := continuous_subtype_val.continuousAt.tendsto.eventually hU
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (hn.and hu)
  obtain ⟨N,hN,hl,hr⟩ := Fourier.parameter_near_one hδ
  have ht := zero_lt_one.trans hl
  have hd : (⟨Fourier.parameter N,ht⟩ : Set.Ioi (0:ℝ))∈Metric.ball one δ := by
    change dist (Fourier.parameter N) 1<δ
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hl)]; linarith
  obtain ⟨hm',hu'⟩ := hh hd
  refine ⟨N,hN,hu',ht,fun hf hχ A B ε hε => torusCubicMean_small ht hf hχ A B ?_ hε⟩
  rwa [pureMixedMean_independent ht hf hχ h₀]

end Petersen.CompactPlanes
