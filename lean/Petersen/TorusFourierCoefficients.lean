import Petersen.TorusFourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod

/-! # Fourier coefficients of smooth periodic functions in angular coordinates -/

noncomputable section
open Complex MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Topology

namespace Petersen.Fourier

/-- One full turn in radian coordinates. -/
abbrev period := 2 * Real.pi

private theorem period_pos : 0 < period := by positivity

/-- Normalized Fourier coefficient on an angular period. -/
def circleCoeff (f : ℝ → ℂ) (k : ℤ) : ℂ := fourierCoeffOn period_pos f k

private theorem coeff_norm_le {f : ℝ → ℂ} {M : ℝ}
    (h : ∀ x ∈ Icc 0 period, ‖f x‖ ≤ M) (k : ℤ) : ‖circleCoeff f k‖ ≤ M := by
  rw [circleCoeff,fourierCoeffOn_eq_integral,sub_zero,norm_smul, Real.norm_of_nonneg (by positivity [period_pos])]
  have hib := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := period)
    (f := fun x : ℝ => fourier (-k) (x : AddCircle period) • f x) (C := M) (by
      intro x hx
      rw [norm_smul]
      have he : ‖fourier (-k) (x : AddCircle period)‖ = 1 := Circle.norm_coe _
      rw [he,one_mul]
      exact h x (Ioc_subset_Icc_self ((uIoc_of_le period_pos.le) ▸ hx)))
  rw [sub_zero,abs_of_pos period_pos] at hib
  calc
    _ ≤ (1 / period) * (M * period) :=
      mul_le_mul_of_nonneg_left hib (by positivity [period_pos])
    _ = _ := by field_simp [period_pos.ne']

private theorem iterated_periodic {f : ℝ → ℂ} (hp : Function.Periodic f period) (r : ℕ) :
    Function.Periodic (iteratedDeriv r f) period := by
  intro x
  have h := congrArg (fun F : ℝ → ℂ => iteratedDeriv r F) (funext hp)
  dsimp only at h
  rw [iteratedDeriv_comp_add_const] at h
  exact congrFun h x

private theorem coeff_deriv {f : ℝ → ℂ} (hs : ContDiff ℝ ∞ f) (hp : Function.Periodic f period)
    {k : ℤ} (hk : k ≠ 0) (r : ℕ) :
    circleCoeff (iteratedDeriv r f) k = (I * (k : ℂ)) ^ r * circleCoeff f k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr := hs.differentiable_iteratedDeriv r (by exact_mod_cast ENat.coe_lt_top r)
    have hc := hs.continuous_iteratedDeriv (r+1) (by exact_mod_cast le_top)
    rw [iteratedDeriv_succ] at hc
    have hparts := fourierCoeffOn_of_hasDerivAt period_pos (f := iteratedDeriv r f) (n := k) hk
      (fun x _ => (hr x).hasDerivAt) (hc.intervalIntegrable _ _)
    have hp' := iterated_periodic hp r 0
    simp only [zero_add] at hp'
    change circleCoeff (iteratedDeriv r f) k = _ at hparts
    simp only [hp', sub_self, mul_zero, zero_sub, ofReal_zero, sub_zero, ← iteratedDeriv_succ] at hparts
    change circleCoeff (iteratedDeriv r f) k =
        1 / (-(2:ℂ) * ↑Real.pi * I * ↑k) *
        -((period:ℂ) * circleCoeff (iteratedDeriv (r+1) f) k) at hparts
    rw [pow_succ, mul_right_comm, ← ih]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    change _ = 1 / _ * -((↑(2*Real.pi) : ℂ) * _) at hparts
    push_cast at hparts
    field_simp [hpi,hk'] at hparts
    linear_combination -hparts


private def kernel (k : ℤ) (x : ℝ) : ℂ := fourier (-k) (x : AddCircle period)

private theorem kernel_cont (k : ℤ) : Continuous (kernel k) :=
  (fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)

private theorem circleCoeff_integral (f : ℝ → ℂ) (k : ℤ) :
    circleCoeff f k = ((period : ℂ)⁻¹) *
      ∫ x in 0..period, kernel k x * f x := by
  simp only [circleCoeff, fourierCoeffOn_eq_integral,sub_zero, one_div, real_smul,
    ofReal_inv, smul_eq_mul,kernel]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp

/-- The coefficient at the pair of integer modes is the iterated normalized integral. -/
def torusCoeff (f : ℝ × ℝ → ℂ) (k : Mode) : ℂ :=
  circleCoeff (fun y => circleCoeff (fun x => f (x,y)) k.1) k.2

private theorem torusCoeff_double (f : ℝ × ℝ → ℂ) (k : Mode) :
    torusCoeff f k = (period:ℂ)⁻¹ ^ 2 *
      ∫ y in 0..period, ∫ x in 0..period, kernel k.2 y * kernel k.1 x * f (x,y) := by
  simp only [torusCoeff, circleCoeff_integral]
  simp_rw [show ∀ (x y : ℝ), kernel k.2 y * kernel k.1 x * f (x,y) =
      kernel k.2 y * (kernel k.1 x * f (x,y)) by intros; ring,
    intervalIntegral.integral_const_mul]
  simp_rw [show ∀ (a b : ℂ), a * ((period:ℂ)⁻¹ * b) = (period:ℂ)⁻¹ * (a*b) by intros; ring,
    intervalIntegral.integral_const_mul]
  ring

private theorem torusCoeff_swap {f : ℝ × ℝ → ℂ} (hf : Continuous f) (k : Mode) :
    torusCoeff (f ∘ Prod.swap) k.swap = torusCoeff f k := by
  simp only [torusCoeff_double, Prod.fst_swap, Prod.snd_swap, Function.comp_apply, Prod.swap_prod_mk]
  congr 1
  simp_rw [intervalIntegral.integral_of_le period_pos.le]
  let H (x y : ℝ) := kernel k.1 x * kernel k.2 y * f (x,y)
  have hc : Continuous (Function.uncurry H) :=
    (((kernel_cont _).comp continuous_fst).mul ((kernel_cont _).comp continuous_snd)).mul hf
  have hi : Integrable (Function.uncurry H)
      ((volume.restrict (Ioc 0 period)).prod (volume.restrict (Ioc 0 period))) := by
    rw [Measure.prod_restrict]
    apply (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  simpa [H,mul_comm (kernel k.2 _) (kernel k.1 _)] using integral_integral_swap hi

private theorem slice_derivative {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (r : ℕ) (x y : ℝ) :
    iteratedDeriv r (fun x => f (x,y)) x =
      iteratedFDeriv ℝ r f (x,y) (fun _ => (1,0)) := by
  let L := ContinuousLinearMap.inl ℝ ℝ ℝ
  have heq : (fun x => f (x,y)) = (fun p : ℝ × ℝ => f ((0,y) + p)) ∘ L := by
    ext x : 1; simp [L]
  have htr : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f ((0,y) + p)) := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, heq, L.iteratedFDeriv_comp_right
    htr _ (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp [L]

private theorem first_frequency_bound {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ y, Function.Periodic (fun x => f (x,y)) period) (r : ℕ) :
    ∃ M : ℝ, ∀ k : Mode, k.1 ≠ 0 → ‖torusCoeff f k‖ * |(k.1:ℝ)| ^ r ≤ M := by
  let D (p : ℝ × ℝ) := iteratedFDeriv ℝ r f p (fun _ => (1,0))
  have hc : Continuous D := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ℝ × ℝ) ℂ
    (fun _ => (1,0))).continuous).comp (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn
    (s := Icc 0 period ×ˢ Icc 0 period)
  refine ⟨M, ?_⟩
  intro k hk
  have hk' : (k.1 : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [← le_div_iff₀ (pow_pos (abs_pos.mpr hk') r)]
  apply coeff_norm_le
  intro y hy
  rw [le_div_iff₀ (pow_pos (abs_pos.mpr hk') r)]
  have h := congrArg norm (coeff_deriv (f := fun x => f (x,y))
    (hf.comp (contDiff_id.prodMk contDiff_const)) (hp y) hk r)
  simp only [norm_mul,norm_pow,norm_I,one_mul,Complex.norm_intCast] at h
  rw [mul_comm, ← h]
  exact coeff_norm_le (fun x hx => by rw [slice_derivative hf]; exact hM _ ⟨hx,hy⟩) _


/-- Smooth periodic data have rapidly decreasing two-dimensional Fourier coefficients. -/
theorem rapid_torusCoeff {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hx : ∀ y, Function.Periodic (fun x => f (x,y)) period)
    (hy : ∀ x, Function.Periodic (fun y => f (x,y)) period) : RapidDecay (torusCoeff f) := by
  intro r
  obtain ⟨A,hA⟩ := first_frequency_bound hf hx r
  obtain ⟨B,hB⟩ := first_frequency_bound (f := f ∘ Prod.swap) (hf.comp (contDiff_snd.prodMk contDiff_fst)) hy r
  let bound := max (max A B * 3^r) ‖torusCoeff f 0‖
  refine ⟨bound, ?_⟩
  have haux {a : ℤ} (h : a ≠ 0) : (1:ℝ) ≤ |(a:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |a| by have := abs_pos.mpr h; omega)
  have est (k : Mode) {b : ℝ} (hb : 0 ≤ b) (h1 : weight k ≤ 3*b)
      (h2 : ‖torusCoeff f k‖ * b^r ≤ max A B) :
      ‖torusCoeff f k‖ * weight k^r ≤ bound := by
    apply le_trans _ (le_max_left _ _)
    calc
      _ ≤ ‖torusCoeff f k‖ * (3*b)^r := by gcongr; exact (weight_pos _).le
      _ = ‖torusCoeff f k‖ * b^r * 3^r := by rw [mul_pow]; ring
      _ ≤ max A B * 3^r := mul_le_mul_of_nonneg_right h2 (by positivity)
  intro k
  by_cases hz : k = 0
  · subst k
    simpa only [weight, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] using (le_max_right (max A B * 3^r) ‖torusCoeff f 0‖)
  rcases le_total |(k.2:ℝ)| |(k.1:ℝ)| with h|h
  · have hn : k.1 ≠ 0 := by
      intro hv; apply hz
      rw [hv,Int.cast_zero,abs_zero] at h
      exact Prod.ext hv (by exact_mod_cast abs_nonpos_iff.mp h)
    exact est k (abs_nonneg _) (by unfold weight; linarith [haux hn])
      ((hA k hn).trans (le_max_left _ _))
  · have hn : k.2 ≠ 0 := by
      intro hv; apply hz
      rw [hv,Int.cast_zero,abs_zero] at h
      exact Prod.ext (by exact_mod_cast abs_nonpos_iff.mp h) hv
    apply est k (abs_nonneg _) (by unfold weight; linarith [haux hn])
    rw [← torusCoeff_swap hf.continuous k]
    exact (hB k.swap hn).trans (le_max_right _ _)

private def harmonic (k : ℤ) (x : ℝ) : ℂ := fourier k (x : AddCircle period)

private theorem harmonic_norm (k : ℤ) (x : ℝ) : ‖harmonic k x‖ = 1 := Circle.norm_coe _

private theorem circle_reconstruct {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Function.Periodic f period) (hs : Summable (circleCoeff f)) (x : ℝ) :
    ∑' k, circleCoeff f k * harmonic k x = f x := by
  letI : Fact (0 < period) := ⟨period_pos⟩
  let F : C(AddCircle period,ℂ) := ⟨hp.lift, continuous_coinduced_dom.mpr hf⟩
  have hF : fourierCoeff F = circleCoeff f := by
    funext k
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, circleCoeff_integral]
    simp only [zero_add, real_smul, one_div, ofReal_inv, smul_eq_mul]
    rfl
  have h := has_pointwise_sum_fourier_series_of_summable (f := F) (hF ▸ hs) (x:AddCircle period)
  simpa only [hF, smul_eq_mul] using h.tsum_eq

private theorem circleCoeff_summable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f period) : Summable (circleCoeff f) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := period)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv 2 (by decide)).continuousOn
  apply ((Real.summable_one_div_int_pow.mpr (by decide : 1<2)).mul_left M).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with k hk
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [mul_one_div,le_div_iff₀ (sq_pos_of_ne_zero hk')]
  have h := congrArg norm (coeff_deriv hf hp hk 2)
  simp only [norm_mul, norm_pow, norm_I,one_mul,Complex.norm_intCast,sq_abs] at h
  rw [mul_comm, ← h]
  exact coeff_norm_le hM _

private theorem continuous_sliceCoeff {f : ℝ × ℝ → ℂ} (hf : Continuous f) (m : ℤ) :
    Continuous (fun y => circleCoeff (fun x => f (x,y)) m) := by
  simp_rw [circleCoeff_integral]
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact ((kernel_cont m).comp continuous_snd).mul (hf.comp continuous_swap)

private theorem term_split (a : ℂ) (m n : ℤ) (x y : ℝ) :
    term a (m,n) (x,y) = a * harmonic m x * harmonic n y := by
  have he (j : ℤ) (s : ℝ) : harmonic j s = exp ((↑j * ↑s) * I) := by
    rw [harmonic, fourier_coe_apply]
    congr 1
    simp only [period, ofReal_mul, ofReal_ofNat]
    field_simp [ofReal_ne_zero.mpr Real.pi_pos.ne']
  change a * exp (↑((m:ℝ)*x + n*y)*I) = _
  rw [he,he, ofReal_add, add_mul, exp_add]
  push_cast; ring

/-- Fourier inversion in both angles for smooth periodic data. -/
theorem synthesize_torusCoeff {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hx : ∀ y, Function.Periodic (fun x => f (x,y)) period)
    (hy : ∀ x, Function.Periodic (fun y => f (x,y)) period) : synthesize (torusCoeff f) = f := by
  have hrapid := rapid_torusCoeff hf hx hy
  have hsum : Summable (fun k => ‖torusCoeff f k‖) := by simpa using hrapid.summable_weighted 0
  funext ⟨x,y⟩
  have hterms : Summable (fun k : Mode => term (torusCoeff f k) k (x,y)) := by
    apply hsum.of_norm_bounded
    rintro ⟨m,n⟩
    simp [term_split,harmonic_norm]
  change ∑' k, term (torusCoeff f k) k (x,y) = f (x,y)
  rw [hterms.tsum_prod]
  have hi (m : ℤ) :
      ∑' n, term (torusCoeff f (m,n)) (m,n) (x,y) =
        circleCoeff (fun u => f (u,y)) m * harmonic m x := by
    let G (v : ℝ) := circleCoeff (fun u => f (u,v)) m
    have hGp : Function.Periodic G period := by intro v; simp only [G,hy _ v]
    have hGs : Summable (circleCoeff G) := (hsum.of_norm.prod_factor m)
    have hG := circle_reconstruct (continuous_sliceCoeff hf.continuous m) hGp hGs y
    simp_rw [term_split, mul_right_comm _ (harmonic m x), tsum_mul_right]
    exact congrArg (· * harmonic m x) hG
  simp_rw [hi]
  have hs : ContDiff ℝ ∞ (fun u => f (u,y)) := hf.comp (contDiff_id.prodMk contDiff_const)
  exact circle_reconstruct hs.continuous (hx y) (circleCoeff_summable hs (hx y)) x

/-- Lemma 7.1 existence, stated for smooth periodic functions in radian coordinates
on the universal cover of the two-torus. -/
theorem exists_smooth_periodic_solution (N : ℕ) (hN : 0 < N) {g : ℝ × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hx : ∀ y, Function.Periodic (fun x => g (x,y)) period)
    (hy : ∀ x, Function.Periodic (fun y => g (x,y)) period) (hmean : torusCoeff g 0 = 0) :
    ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ x (m : Mode), f (x + (2*Real.pi*m.1, 2*Real.pi*m.2)) = f x) ∧
      correctionOperator (parameter N) f = g := by
  simpa only [synthesize_torusCoeff hg hx hy] using
    solve_synthesized N hN (torusCoeff g) (rapid_torusCoeff hg hx hy) hmean


private theorem circleCoeff_tsum {ι : Type*} [Countable ι] (F : ι → ℝ → ℂ)
    (hc : ∀ i, Continuous (F i)) {M : ι → ℝ} (hs : Summable M) (hb : ∀ i x, ‖F i x‖ ≤ M i) (n : ℤ) :
    circleCoeff (fun x => ∑' i, F i x) n = ∑' i, circleCoeff (F i) n := by
  let G (i : ι) : C(ℝ,ℂ) := ⟨fun x => kernel n x * F i x, (kernel_cont n).mul (hc i)⟩
  have hG (i : ι) (x : ℝ) : ‖G i x‖ ≤ M i := by
    change ‖kernel n x * F i x‖ ≤ M i
    rw [norm_mul, show ‖kernel n x‖ = 1 from Circle.norm_coe _, one_mul]
    exact hb i x
  have hsum : Summable (fun i => ‖(G i).restrict
      (⟨uIcc 0 period,isCompact_uIcc⟩ : Compacts ℝ)‖) := by
    apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
    exact fun i => (ContinuousMap.norm_le _ ((norm_nonneg _).trans (hG i 0))).2 (fun x => hG i x)
  simp_rw [circleCoeff_integral, ← tsum_mul_left]
  rw [tsum_mul_left]
  congr 1
  exact (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum).symm

private theorem circleCoeff_harmonic (c : ℂ) (m n : ℤ) :
    circleCoeff (fun x => c * harmonic m x) n = if n = m then c else 0 := by
  rw [circleCoeff, show (fun x => c * harmonic m x) = fun x => c * (harmonic m) x from rfl,
    fourierCoeffOn.const_mul]
  letI : Fact (0 < period) := ⟨period_pos⟩
  have h : fourierCoeffOn period_pos (harmonic m) n =
      (fourierCoeff (T := period) (fourier m) n) := by
    change circleCoeff (harmonic m) n = _
    rw [circleCoeff_integral, fourierCoeff_eq_intervalIntegral _ _ 0]
    simp only [zero_add, one_div, real_smul, ofReal_inv,smul_eq_mul]
    rfl
  rw [h, fourierCoeff_fourier]
  by_cases e : n = m
  · subst n; simp
  · simp [e]

private theorem torusCoeff_term (a : ℂ) (j k : Mode) :
    torusCoeff (term a j) k = if k = j then a else 0 := by
  obtain ⟨i,h⟩ := j
  obtain ⟨m,n⟩ := k
  simp only [torusCoeff,term_split,mul_right_comm _ (harmonic i _)]
  simp_rw [circleCoeff_harmonic]
  by_cases e : m = i
  · simp [e, circleCoeff_harmonic]
  · simp [e]
    simpa using circleCoeff_harmonic 0 h n

/-- Fourier analysis recovers each individual coefficient of a synthesized ℓ¹ series. -/
theorem torusCoeff_synthesize {a : Mode → ℂ} (ha : Summable fun k => ‖a k‖) :
    torusCoeff (synthesize a) = a := by
  funext k
  let F (j : Mode) := term (a j) j
  have hF (j : Mode) : Continuous (F j) := (term_smooth _ _).continuous
  have hb (j : Mode) (p : ℝ × ℝ) : ‖F j p‖ ≤ ‖a j‖ := by
    obtain ⟨i,n⟩ := j; obtain ⟨x,y⟩ := p
    simp [F,term_split,harmonic_norm]
  change circleCoeff (fun y => circleCoeff (fun x => ∑' j, F j (x,y)) k.1) k.2 = _
  simp_rw [circleCoeff_tsum (fun j x => F j (x,_)) (fun j => (hF j).comp
    (continuous_id.prodMk continuous_const)) ha (fun j x => hb j (x,_))]
  rw [circleCoeff_tsum _ (fun j => continuous_sliceCoeff (hF j) _) ha
    (fun j y => coeff_norm_le (fun x _ => hb j (x,y)) _) _]
  change ∑' j, torusCoeff (term (a j) j) k = a k
  simp_rw [torusCoeff_term]
  exact tsum_eq_single k (fun j hj => by simp [Ne.symm hj]) |>.trans (by simp)

private theorem weighted_eigen_summable {a : Mode → ℂ} (ha : RapidDecay a) (t : ℝ) :
    Summable (fun k => ‖(eigenvalue t k : ℂ) * a k‖) := by
  let K := |1+t| + |t|
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hf (k : Mode) : |frequency t k| ≤ K * weight k := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ : |(k.1:ℝ)| ≤ weight k := by unfold weight; linarith [abs_nonneg (k.2:ℝ)]
    have h₂ : |(k.2:ℝ)| ≤ weight k := by unfold weight; linarith [abs_nonneg (k.1:ℝ)]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))).trans_eq (add_mul ..).symm
  let C := K^2 / (2*(1+2*t)^2)
  apply ((ha.summable_weighted 2).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  have he : 0 ≤ eigenvalue t k := by unfold eigenvalue; positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he]
  calc
    _ ≤ ((K * weight k)^2 / (2*(1+2*t)^2)) * ‖a k‖ := by
      unfold eigenvalue
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← sq_abs (frequency t k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf k) 2
    _ = _ := by dsimp [C]; ring

/-- The zero-mean solution of the angular equation is unique as a smooth periodic function. -/
theorem existsUnique_smooth_periodic_solution (N : ℕ) (hN : 0 < N) {g : ℝ × ℝ → ℂ}
    (hg : ContDiff ℝ ∞ g) (hx : ∀ y, Function.Periodic (fun x => g (x,y)) period)
    (hy : ∀ x, Function.Periodic (fun y => g (x,y)) period) (hmean : torusCoeff g 0 = 0) :
    ∃! f : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ y, Function.Periodic (fun x => f (x,y)) period) ∧
      (∀ x, Function.Periodic (fun y => f (x,y)) period) ∧
      torusCoeff f 0 = 0 ∧ correctionOperator (parameter N) f = g := by
  obtain ⟨a,⟨ha,ha₀,he⟩,huniq⟩ := existsUnique_fourier_solution N hN (torusCoeff g)
    (rapid_torusCoeff hg hx hy) hmean
  have has : Summable (fun k => ‖a k‖) := by simpa using ha.summable_weighted 0
  refine ⟨synthesize a, ⟨ha.smooth_synthesize, ?_, ?_, by rwa [torusCoeff_synthesize has], ?_⟩, ?_⟩
  · intro y x
    simpa using synthesize_periodic a (x,y) (1,0)
  · intro x y
    simpa using synthesize_periodic a (x,y) (0,1)
  · ext x : 1
    rw [correction_synthesize ha]
    simp_rw [he, synthesize_torusCoeff hg hx hy]
  · rintro f ⟨hf,hfx,hfy,hm,hsol⟩
    have hrep := synthesize_torusCoeff hf hfx hfy
    have hdec := rapid_torusCoeff hf hfx hfy
    have hc : torusCoeff f = a := by
      apply huniq _ ⟨hdec,hm,?_⟩
      have h := congrArg torusCoeff hsol
      conv at h => lhs; rw [← hrep]
      simp_rw [show correctionOperator (parameter N) (synthesize (torusCoeff f)) =
        synthesize (fun k => (eigenvalue (parameter N) k : ℂ) * torusCoeff f k) from
        funext (correction_synthesize hdec _)] at h
      rw [torusCoeff_synthesize (weighted_eigen_summable hdec _)] at h
      exact congrFun h
    exact hrep.symm.trans (congrArg synthesize hc)


/-- Normalized angular integral with real values. -/
def angularMean (f : ℝ × ℝ → ℝ) : ℝ :=
  period⁻¹ ^ 2 * ∫ y in 0..period, ∫ x in 0..period, f (x,y)

/-- Real form of `correctionOperator`. -/
def realCorrection (t : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(2 * (1+2*t)^2)⁻¹ * iteratedFDeriv ℝ 2 f p (fun _ => (1+t,t))

private theorem coeff_zero_eq (f : ℝ × ℝ → ℂ) :
    torusCoeff f 0 = (period⁻¹ ^ 2 : ℝ) • ∫ y in 0..period, ∫ x in 0..period, f (x,y) := by
  rw [torusCoeff_double]
  simp [kernel,Complex.real_smul]

private theorem coeff_cast_zero (f : ℝ × ℝ → ℝ) :
    torusCoeff (fun p => (f p : ℂ)) 0 = (angularMean f : ℂ) := by
  rw [coeff_zero_eq]
  simp only [angularMean,intervalIntegral.integral_ofReal,Complex.real_smul,ofReal_mul]

private theorem mean_re {f : ℝ × ℝ → ℂ} (hf : Continuous f) :
    angularMean (fun p => (f p).re) = (torusCoeff f 0).re := by
  rw [coeff_zero_eq,Complex.smul_re, smul_eq_mul]
  unfold angularMean
  congr 1
  have hi (y : ℝ) : (∫ x in 0..period, reCLM (f (x,y))) = reCLM (∫ x in 0..period, f (x,y)) :=
    reCLM.intervalIntegral_comp_comm (μ := volume) ((hf.comp
    (continuous_id.prodMk (continuous_const (y := y)))).intervalIntegrable 0 period)
  change (∫ y in 0..period, ∫ x in 0..period, reCLM (f (x,y))) = _
  simp_rw [hi]
  apply reCLM.intervalIntegral_comp_comm
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y x => f (x,y)) (hf.comp continuous_swap) _ _).intervalIntegrable _ _

private theorem correction_smul (t : ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    correctionOperator t f p =
    (-(2*(1+2*t)^2)⁻¹ : ℝ) • iteratedFDeriv ℝ 2 f p (fun _ => (1+t,t)) := by
  simp [correctionOperator,Complex.real_smul,div_eq_mul_inv,mul_comm]

private theorem realCorrection_re (t : ℝ) {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    realCorrection t (fun x => (f x).re) p = (correctionOperator t f p).re := by
  rw [realCorrection,correction_smul,Complex.smul_re,smul_eq_mul]
  congr 1
  change iteratedFDeriv ℝ 2 (reCLM ∘ f) p _ = _
  rw [reCLM.iteratedFDeriv_comp_left hf.contDiffAt (by decide)]
  rfl

private theorem complexCorrection_ofReal (t : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (p : ℝ × ℝ) : correctionOperator t (fun x => (f x : ℂ)) p = (realCorrection t f p : ℂ) := by
  rw [correction_smul,realCorrection,ofReal_mul,Complex.real_smul]
  congr 1
  change iteratedFDeriv ℝ 2 (ofRealCLM ∘ f) p _ = _
  rw [ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt (by decide)]
  rfl

/-- Lemma 7.1 for real-valued smooth torus functions in angular coordinates. -/
theorem existsUnique_real_solution (N : ℕ) (hN : 0 < N) {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hx : ∀ y, Function.Periodic (fun x => g (x,y)) period)
    (hy : ∀ x, Function.Periodic (fun y => g (x,y)) period) (hmean : angularMean g = 0) :
    ∃! f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ y, Function.Periodic (fun x => f (x,y)) period) ∧
      (∀ x, Function.Periodic (fun y => f (x,y)) period) ∧
      angularMean f = 0 ∧ realCorrection (parameter N) f = g := by
  obtain ⟨F,⟨hF,hFx,hFy,hFm,hFe⟩,huniq⟩ := existsUnique_smooth_periodic_solution N hN
    (g := fun x => (g x : ℂ)) (ofRealCLM.contDiff.comp hg)
    (fun y x => congrArg ((↑) : ℝ → ℂ) (hx y x)) (fun x y => congrArg ((↑) : ℝ → ℂ) (hy x y))
    (by rw [coeff_cast_zero,hmean,ofReal_zero])
  refine ⟨fun x => (F x).re, ⟨reCLM.contDiff.comp hF,fun y x => congrArg re (hFx y x),
    fun x y => congrArg re (hFy x y), by rw [mean_re hF.continuous,hFm,zero_re], ?_⟩, ?_⟩
  · funext x
    rw [realCorrection_re _ hF, hFe]
    rfl
  · rintro f ⟨hf,hfx,hfy,hm,he⟩
    have hc : (fun x => (f x : ℂ)) = F := by
      apply huniq (fun z => (f z : ℂ)) ⟨ofRealCLM.contDiff.comp hf, fun y x => congrArg ((↑) : ℝ → ℂ) (hfx y x),
        fun x y => congrArg ((↑) : ℝ → ℂ) (hfy x y), by rw [coeff_cast_zero,hm,ofReal_zero],?_⟩
      funext x
      rw [complexCorrection_ofReal _ hf,he]
    exact funext fun x => congrArg re (congrFun hc x)

end Petersen.Fourier
