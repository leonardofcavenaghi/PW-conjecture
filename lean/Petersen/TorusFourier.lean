import Petersen.Fourier
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Smooth Fourier synthesis on the angular cover of the equatorial torus -/

noncomputable section
open scoped ContDiff
open Complex

namespace Petersen.Fourier

private def axisWeight (n : ℤ) : ℝ := 1 + |(n : ℝ)|

private theorem axisWeight_pos (n : ℤ) : 0 < axisWeight n := by unfold axisWeight; positivity

private theorem summable_axisWeight : Summable (fun n : ℤ => 1 / axisWeight n ^ 2) := by
  apply Summable.of_nat_of_neg
  all_goals
    have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    apply h.congr
    intro n
    simp [axisWeight,add_comm]

/-- Every polynomially weighted sum of the absolute coefficients converges. -/
theorem RapidDecay.summable_weighted {a : Mode → ℂ} (ha : RapidDecay a) (r : ℕ) :
    Summable (fun k => ‖a k‖ * weight k ^ r) := by
  obtain ⟨M,hM⟩ := ha (r+4)
  have hprod := summable_axisWeight.mul_of_nonneg summable_axisWeight
    (fun n => by positivity [axisWeight_pos n]) (fun n => by positivity [axisWeight_pos n])
  apply (hprod.mul_left M).of_nonneg_of_le (fun k => by positivity [weight_pos k])
  intro k
  have h₁ : axisWeight k.1 ≤ weight k := by dsimp [axisWeight,weight]; linarith [abs_nonneg (k.2:ℝ)]
  have h₂ : axisWeight k.2 ≤ weight k := by dsimp [axisWeight,weight]; linarith [abs_nonneg (k.1:ℝ)]
  have hD : axisWeight k.1^2 * axisWeight k.2^2 ≤ weight k ^ 4 := by
    rw [show weight k ^ 4 = weight k^2 * weight k^2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ (axisWeight_pos _).le h₁ 2)
      (pow_le_pow_left₀ (axisWeight_pos _).le h₂ 2) (by positivity) (by positivity)
  rw [div_mul_div_comm, one_mul, mul_one_div, le_div_iff₀ (by positivity [axisWeight_pos k.1, axisWeight_pos k.2])] 
  calc
    _ ≤ ‖a k‖ * weight k ^ r * weight k ^ 4 :=
      mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hD) (by positivity [weight_pos k])
    _ = ‖a k‖ * weight k ^ (r+4) := by rw [pow_add]; ring
    _ ≤ M := hM k

/-- Pairing of the integer Fourier mode with the angular coordinate. -/
def angle (k : Mode) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (k.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (k.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem angle_norm (k : Mode) : ‖angle k‖ ≤ weight k := by
  unfold angle
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, ContinuousLinearMap.norm_fst, ContinuousLinearMap.norm_snd]
  simp [weight, Real.norm_eq_abs]

private def wave (a : ℂ) (s : ℝ) : ℂ := a * exp (s * I)

private theorem wave_deriv (a : ℂ) (s : ℝ) :
    HasDerivAt (wave a) (wave (a * I) s) s := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := ofRealCLM.hasFDerivAt.hasDerivAt
  convert ((h.mul_const I).cexp.const_mul a) using 1
  simp [wave, mul_assoc, mul_comm]

private theorem wave_iterated (a : ℂ) (n : ℕ) :
    iteratedDeriv n (wave a) = wave (a * I^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext s : 1
    simpa [pow_succ,mul_assoc] using (wave_deriv (a * I^n) s).deriv

private theorem wave_smooth (a : ℂ) : ContDiff ℝ ∞ (wave a) :=
  contDiff_const.mul (Complex.contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const))

/-- Fourier term in radian coordinates on the universal cover. -/
def term (a : ℂ) (k : Mode) := wave a ∘ angle k

theorem term_smooth (a : ℂ) (k : Mode) : ContDiff ℝ ∞ (term a k) :=
  (wave_smooth _).comp (angle k).contDiff

private theorem term_iterated_bound (a : ℂ) (k : Mode) (n : ℕ) (x : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (term a k) x‖ ≤ ‖a‖ * weight k ^ n := by
  rw [term, (angle k).iteratedFDeriv_comp_right (wave_smooth a) _ (by exact_mod_cast le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_fin, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    wave_iterated, wave, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
    norm_exp_ofReal_mul_I]
  gcongr
  exact angle_norm k

/-- The Fourier series of a rapidly decreasing sequence is smooth in both angles. -/
def synthesize (a : Mode → ℂ) (x : ℝ × ℝ) : ℂ := ∑' k, term (a k) k x

theorem RapidDecay.smooth_synthesize {a : Mode → ℂ} (ha : RapidDecay a) :
    ContDiff ℝ ∞ (synthesize a) :=
  contDiff_tsum (fun k => term_smooth (a k) k) (fun n _ => ha.summable_weighted n)
    (fun n k x _ => term_iterated_bound (a k) k n x)


/-- The second-order operator of Lemma 7.1 in the angular coordinates,
where half of the horizontal field is `(1+t,t)`. -/
def correctionOperator (t : ℝ) (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  -(iteratedFDeriv ℝ 2 f x (fun _ => (1+t,t))) / (2 * (1 + 2*(t:ℂ))^2)

private theorem angular_hessian_term (t : ℝ) (a : ℂ) (k : Mode) (x : ℝ × ℝ) :
    iteratedFDeriv ℝ 2 (term a k) x (fun _ => (1+t,t)) =
      -((frequency t k : ℂ)^2) * term a k x := by
  rw [term, (angle k).iteratedFDeriv_comp_right (wave_smooth a) _ (by decide)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, wave_iterated, Function.comp_apply,
    Finset.prod_const, Finset.card_fin, Complex.I_sq]
  have heq : angle k (1+t,t) = frequency t k := by
    change k.1*(1+t) + k.2*t = _
    unfold frequency
    ring
  rw [heq, Complex.real_smul, ofReal_pow]
  unfold wave
  ring

/-- Termwise action of the geometric operator, including its normalization. -/
theorem correction_synthesize {a : Mode → ℂ} (ha : RapidDecay a) (t : ℝ) (x : ℝ × ℝ) :
    correctionOperator t (synthesize a) x = synthesize (fun k => (eigenvalue t k : ℂ) * a k) x := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℂ (fun _ => (1+t,t))
  have hs : Summable (fun k => iteratedFDeriv ℝ 2 (term (a k) k) x) :=
    (ha.summable_weighted 2).of_norm_bounded (fun k => term_iterated_bound (a k) k 2 x)
  unfold correctionOperator synthesize
  rw [iteratedFDeriv_tsum_apply (fun k => term_smooth (a k) k)
    (fun n _ => ha.summable_weighted n) (fun n k y _ => term_iterated_bound (a k) k n y)
    (by exact_mod_cast le_top)]
  change -(ev (∑' k, iteratedFDeriv ℝ 2 (term (a k) k) x)) / _ = _
  rw [ev.map_tsum hs, ← tsum_neg, ← tsum_div_const]
  apply tsum_congr
  intro k
  change (-(iteratedFDeriv ℝ 2 (term (a k) k) x (fun _ => (1+t,t)))) / _ = _
  rw [angular_hessian_term]
  simp only [term, Function.comp_apply, wave, eigenvalue, ofReal_div, ofReal_pow, ofReal_mul,
    ofReal_add, ofReal_ofNat, ofReal_one, neg_mul, neg_neg]
  ring

/-- Synthesis commutes with shifting either angular argument by an integer number of turns. -/
theorem synthesize_periodic (a : Mode → ℂ) (x : ℝ × ℝ) (m : Mode) :
    synthesize a (x + (2*Real.pi*m.1, 2*Real.pi*m.2)) = synthesize a x := by
  apply tsum_congr
  intro k
  have hangle : angle k (2*Real.pi*m.1, 2*Real.pi*m.2) =
      (↑(k.1*m.1+k.2*m.2 : ℤ) : ℝ) * (2*Real.pi) := by
    change k.1*(2*Real.pi*m.1)+k.2*(2*Real.pi*m.2) = _
    push_cast
    ring
  simp only [term, Function.comp_apply, wave, map_add, hangle, ofReal_add, add_mul, exp_add]
  rw [ofReal_mul, ofReal_intCast, ofReal_mul, ofReal_ofNat, mul_assoc,
    exp_int_mul_two_pi_mul_I, mul_one]

/-- Existence of a smooth periodic solution for every rapidly decreasing
zero-mean Fourier representation on the equatorial torus. -/
theorem solve_synthesized (N : ℕ) (hN : 0 < N) (g : Mode → ℂ) (hg : RapidDecay g)
    (hg₀ : g 0 = 0) :
    ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ x (m : Mode), f (x + (2*Real.pi*m.1, 2*Real.pi*m.2)) = f x) ∧
      correctionOperator (parameter N) f = synthesize g := by
  obtain ⟨a,⟨ha,_,he⟩,_⟩ := existsUnique_fourier_solution N hN g hg hg₀
  exact ⟨synthesize a, ha.smooth_synthesize, synthesize_periodic a,
    funext fun x => (correction_synthesize ha (parameter N) x).trans (by simp_rw [he])⟩

end Petersen.Fourier
