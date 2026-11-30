import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small divisors on the equatorial torus

Section 7 uses Fourier modes indexed by two integers. We prove the lower bound
for the explicit choice of parameter in Section 8, the polynomial bound on
the inverse eigenvalue, and inversion on rapidly decreasing coefficient sequences.
-/

namespace Petersen.Fourier

abbrev Mode := ℤ × ℤ

/-- The weight used in the small-divisor estimate. -/
def weight (k : Mode) : ℝ := 1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|

theorem weight_pos (k : Mode) : 0 < weight k := by
  unfold weight
  positivity

noncomputable def parameter (N : ℕ) : ℝ := 1 + Real.sqrt 2 / N

/-- Section 8 can choose a parameter of the stated form in any interval to the right of 1. -/
theorem parameter_near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ 1 < parameter N ∧ parameter N < 1 + ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt 2 / ε)
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hN' : 0 < (N : ℝ) := lt_trans (div_pos hs hε) hN
  refine ⟨N, by exact_mod_cast hN', ?_, ?_⟩
  · exact lt_add_of_pos_right _ (div_pos hs hN')
  · exact add_lt_add_right ((div_lt_iff₀ hN').2 (by
      linarith [(div_lt_iff₀ hε).1 hN])) _

/-- The frequency entering the horizontal derivative, with its common factor 2 removed. -/
def frequency (t : ℝ) (k : Mode) : ℝ := (1 + t) * k.1 + t * k.2

private theorem irrational_linear_ne_zero (x : ℝ) (hx : Irrational x)
    (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : (a : ℝ) + x * b ≠ 0 := by
  intro hz
  by_cases hb : b = 0
  · simp [hb] at hz
    exact h.elim (fun ha => ha hz) (fun hb' => hb' hb)
  · apply hx.ne_rational (-a) b
    apply (eq_div_iff (by exact_mod_cast hb : (b : ℝ) ≠ 0)).2
    push_cast
    linarith

/-- The norm of a nonzero element of ℤ[√2] is a nonzero integer. -/
private theorem norm_lower (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ |(a : ℝ) + Real.sqrt 2 * b| * |(a : ℝ) - Real.sqrt 2 * b| := by
  have hp := irrational_linear_ne_zero _ irrational_sqrt_two a b hn
  have hm := irrational_linear_ne_zero _ irrational_sqrt_two.neg a b hn
  have hprod : ((a : ℝ) + Real.sqrt 2 * b) * ((a : ℝ) - Real.sqrt 2 * b)
      = (↑(a ^ 2 - 2 * b ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination -(b:ℝ)^2 * Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have hnz : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
    intro hz
    have hminus : (a : ℝ) - Real.sqrt 2 * b ≠ 0 := by simpa [sub_eq_add_neg] using hm
    apply mul_ne_zero hp hminus
    rw [hprod, hz, Int.cast_zero]
  rw [← abs_mul, hprod, ← Int.cast_abs]
  exact_mod_cast (show (1:ℤ) ≤ |a ^ 2 - 2 * b ^ 2| by
    have := abs_pos.2 hnz
    omega)

/-- Section 7's small-divisor estimate, directly for the unnormalized
frequency used in the eigenvalue formula. The constant may depend on N. -/
theorem frequency_lower (N : ℕ) (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : Mode, k ≠ 0 →
      C / weight k ≤ |frequency (parameter N) k| := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  let D : ℝ := 2 * N + Real.sqrt 2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1 / ((N:ℝ) * D), by positivity, ?_⟩
  rintro ⟨m,n⟩ hk
  let a : ℤ := N * (2 * m + n)
  let b : ℤ := m + n
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! e
    obtain ⟨ha,hb⟩ := e
    have hNz : (N:ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hN)
    have hmn : 2 * m + n = 0 := (mul_eq_zero.mp ha).resolve_left hNz
    change m + n = 0 at hb
    apply hk
    exact Prod.ext (by change m = 0; omega) (by change n = 0; omega)
  have hnorm := norm_lower a b hab
  have hfreq : (a:ℝ) + Real.sqrt 2 * b = N * frequency (parameter N) (m,n) := by
    dsimp [a,b,parameter,frequency]
    push_cast
    field_simp
    ring
  have hconj : |(a : ℝ) - Real.sqrt 2 * b| ≤ D * weight (m,n) := by
    have ha : |(a : ℝ)| ≤ N * (2 * |(m:ℝ)| + |(n:ℝ)|) := by
      dsimp [a]
      push_cast
      rw [abs_mul, abs_of_nonneg hNR.le]
      apply mul_le_mul_of_nonneg_left _ hNR.le
      simpa [abs_mul] using abs_add_le (2 * (m:ℝ)) (n:ℝ)
    have hb : |(b : ℝ)| ≤ |(m:ℝ)| + |(n:ℝ)| := by
      simpa [b] using abs_add_le (m:ℝ) (n:ℝ)
    calc
      _ ≤ |(a:ℝ)| + |Real.sqrt 2 * b| := abs_sub _ _
      _ ≤ N * (2 * |(m:ℝ)| + |(n:ℝ)|) + Real.sqrt 2 * (|(m:ℝ)| + |(n:ℝ)|) := by
        rw [abs_mul, abs_of_nonneg hs]
        exact add_le_add ha (mul_le_mul_of_nonneg_left hb hs)
      _ ≤ _ := by
        dsimp [D, weight]
        nlinarith [mul_nonneg hNR.le (abs_nonneg (n:ℝ))]
  have hbound := hnorm.trans (mul_le_mul_of_nonneg_left hconj (abs_nonneg _))
  rw [hfreq, abs_mul, abs_of_nonneg hNR.le] at hbound
  rw [div_div, div_le_iff₀ (mul_pos (mul_pos hNR hD) (weight_pos _))]
  linarith only [hbound, show (N:ℝ) * |frequency (parameter N) (m,n)| * (D * weight (m,n))
     = |frequency (parameter N) (m,n)| * ((N:ℝ) * D * weight (m,n)) by ring]

/-- Eigenvalue of the correcting operator on mode k. -/
noncomputable def eigenvalue (t : ℝ) (k : Mode) : ℝ :=
  frequency t k ^ 2 / (2 * (1 + 2 * t) ^ 2)

/-- The inverse eigenvalues grow at most quadratically in the Fourier mode. -/
theorem eigenvalue_estimate (N : ℕ) (hN : 0 < N) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : Mode, k ≠ 0 →
      0 < eigenvalue (parameter N) k ∧
      (eigenvalue (parameter N) k)⁻¹ ≤ K * weight k ^ 2 := by
  obtain ⟨C,hC,hfreq⟩ := frequency_lower N hN
  let t := parameter N
  have ht : 0 < t := by dsimp [t, parameter]; positivity
  have hq : 0 < 2 * (1 + 2*t)^2 := by positivity
  refine ⟨(2 * (1 + 2*t)^2) / C ^ 2, by positivity, ?_⟩
  intro k hk
  have h := (div_le_iff₀ (weight_pos k)).1 (hfreq k hk)
  have hsq : C^2 ≤ frequency t k ^ 2 * weight k ^ 2 := by
    rw [← sq_abs (frequency t k), ← mul_pow]
    exact pow_le_pow_left₀ hC.le h 2
  have hfreqpos : 0 < |frequency t k| := (div_pos hC (weight_pos _)).trans_le (hfreq k hk)
  have hf : 0 < frequency t k ^ 2 := sq_pos_of_ne_zero (abs_pos.1 hfreqpos)
  refine ⟨div_pos hf hq, ?_⟩
  change (frequency t k ^ 2 / _)⁻¹ ≤ _ * _
  rw [inv_div, div_le_iff₀ hf]
  calc
    _ = (2 * (1 + 2*t)^2 / C^2) * C^2 := (div_mul_cancel₀ _ (pow_ne_zero _ hC.ne')).symm
    _ ≤ (2 * (1 + 2*t)^2 / C^2) * (frequency t k ^ 2 * weight k ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- Rapid decrease of the coefficients at every polynomial order. -/
def RapidDecay (g : Mode → ℂ) : Prop :=
  ∀ r : ℕ, ∃ M : ℝ, ∀ k, ‖g k‖ * weight k ^ r ≤ M

/-- Fourier-coefficient version of Lemma 7.1. The zero mode prescribes the mean.
The smooth-function statement additionally requires Fourier analysis on the torus. -/
theorem existsUnique_fourier_solution (N : ℕ) (hN : 0 < N)
    (g : Mode → ℂ) (hg : RapidDecay g) (hg₀ : g 0 = 0) :
    ∃! f : Mode → ℂ, RapidDecay f ∧ f 0 = 0 ∧
      ∀ k, (eigenvalue (parameter N) k : ℂ) * f k = g k := by
  let multiplier := eigenvalue (parameter N)
  let f (k : Mode) : ℂ := g k / (multiplier k : ℂ)
  obtain ⟨K,hK,he⟩ := eigenvalue_estimate N hN
  have he' (k : Mode) (hk : k ≠ 0) : (multiplier k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (he k hk).1.ne'
  have hf₀ : f 0 = 0 := by simp [f,hg₀]
  refine ⟨f, ⟨?_,hf₀,?_⟩,?_⟩
  · intro r
    obtain ⟨M,hM⟩ := hg (r + 2)
    refine ⟨K * M, ?_⟩
    intro k
    by_cases hk : k = 0
    · subst k
      have hM₀ := hM 0
      simp [hg₀] at hM₀
      simpa [hf₀] using mul_nonneg hK.le hM₀
    · have hkpos := (he k hk).1
      change ‖g k / (multiplier k : ℂ)‖ * weight k ^ r ≤ K * M
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hkpos, div_eq_mul_inv]
      calc
        _ ≤ ‖g k‖ * (K * weight k ^ 2) * weight k ^ r :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (he k hk).2 (norm_nonneg _))
            (pow_nonneg (weight_pos _).le _)
        _ = K * (‖g k‖ * weight k ^ (r + 2)) := by rw [pow_add]; ring
        _ ≤ K * M := mul_le_mul_of_nonneg_left (hM k) hK.le
  · intro k
    by_cases hk : k = 0
    · simp [hk,hf₀,hg₀]
    · change (multiplier k : ℂ) * (g k / (multiplier k : ℂ)) = g k
      rw [mul_comm, div_mul_cancel₀ _ (he' k hk)]
  · rintro f' ⟨_,hf'₀,hf'⟩
    funext k
    by_cases hk : k = 0
    · simp [hk,hf'₀,hf₀]
    · exact (eq_div_iff (he' k hk)).2 (by simpa [mul_comm] using hf' k)

end Petersen.Fourier
