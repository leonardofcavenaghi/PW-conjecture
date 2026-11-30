import Petersen.Coefficients
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.LinearCombination

/-! # Angular integrals in Lemma 5.1

A periodic primitive eliminates the poles at `z = -3`. For the remaining
simple pole at `-15` we use a smooth arctangent primitive on the entire real line.
This avoids differentiating a parameter-dependent integral. -/

noncomputable section

namespace Petersen.Coefficients

open Real

private def z (x : ℝ) := sin x ^ 2
private def wave (x : ℝ) := sin x * cos x

private theorem z_nonneg (x : ℝ) : 0 ≤ z x := sq_nonneg _
private theorem wave_sq (x : ℝ) : wave x ^ 2 = z x * (1 - z x) := by
  unfold wave z
  rw [mul_pow, ← cos_sq']

private theorem dz (x : ℝ) : HasDerivAt z (2 * wave x) x := by
  exact ((hasDerivAt_sin x).pow 2).congr_deriv (by simp [wave]; ring)

private theorem dwave (x : ℝ) : HasDerivAt wave (1 - 2 * z x) x := by
  apply ((hasDerivAt_sin x).mul (hasDerivAt_cos x)).congr_deriv
  unfold z
  nlinarith [sin_sq_add_cos_sq x]

/-- Removing a linear polynomial and a double pole by integration by parts. -/
private def correction (a b k x : ℝ) :=
  wave x * (a*z x + b + k / (z x + 3)^2)

private theorem dcorrection (a b k x : ℝ) :
    HasDerivAt (correction a b k)
      ((1 - 2*z x)*(a*z x + b + k/(z x+3)^2) +
        2*z x*(1-z x)*(a - 2*k/(z x+3)^3)) x := by
  have h : z x + 3 ≠ 0 := by linarith [z_nonneg x]
  apply ((dwave x).mul (((dz x).const_mul a |>.add_const b).add
    ((hasDerivAt_const x k).div (((dz x).add_const 3).pow 2) (pow_ne_zero _ h)))).congr_deriv
  dsimp
  field_simp [h]
  ring_nf
  rw [wave_sq]
  ring

/-- Angle of the ellipse with semiaxes `1` and `r`, lifted continuously to ℝ. -/
private def phase (r x : ℝ) :=
  x + arctan ((r-1)*wave x / (1+(r-1)*z x))

private theorem phase_algebra (n d n' d' : ℝ) (hd : d ≠ 0) :
    1 + 1/(1+(n/d)^2) * ((n'*d-n*d')/d^2) =
      (d^2+n^2+n'*d-n*d')/(d^2+n^2) := by
  have h : 0 < d^2+n^2 := by positivity
  field_simp
  ring

private theorem dphase {r : ℝ} (hr : 1 < r) (x : ℝ) :
    HasDerivAt (phase r) (r/(1+(r^2-1)*z x)) x := by
  let n := (r-1)*wave x
  let d := 1+(r-1)*z x
  have hd : d ≠ 0 := by dsimp [d]; nlinarith [z_nonneg x, mul_nonneg (sub_nonneg.mpr hr.le) (z_nonneg x)]
  apply ((hasDerivAt_id' x).add ((((dwave x).const_mul (r-1)).div
    (((dz x).const_mul (r-1)).const_add 1) hd).arctan)).congr_deriv
  change 1 + 1/(1+(n/d)^2) * (((r-1)*(1-2*z x)*d-n*((r-1)*(2*wave x)))/d^2) = _
  rw [phase_algebra _ _ _ _ hd]
  have hden : d^2+n^2 = 1+(r^2-1)*z x := by
    unfold d n
    linear_combination (r-1)^2 * wave_sq x
  rw [show d^2+n^2+(r-1)*(1-2*z x)*d-n*((r-1)*(2*wave x)) = r by
    unfold d n
    linear_combination -(r-1)^2 * wave_sq x, hden]

private def polePrimitive (x : ℝ) := (sqrt 15 / 60) * phase (4 * sqrt 15 / 15) x

private theorem dpole (x : ℝ) : HasDerivAt polePrimitive (1/(z x+15)) x := by
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 15)
  have hr : 1 < 4 * sqrt 15 / 15 := by
    have : (15/4:ℝ) < sqrt 15 := lt_sqrt_of_sq_lt (by norm_num)
    linarith
  apply ((dphase hr x).const_mul (sqrt 15 / 60)).congr_deriv
  rw [show (4 * sqrt 15 / 15)^2 = (16/15:ℝ) by nlinarith]
  have hz := z_nonneg x
  field_simp
  nlinarith

/-- Normalized angular mean with the angular coordinate running from zero to `2π`. -/
def angularMean (f : ℝ → ℝ) : ℝ := (∫ x in 0..(2 * π), f x) / (2 * π)

/-- Average a rational function expressed as a constant, a simple pole, and
the derivative of an explicit periodic correction. -/
private theorem mean_from_primitive (f : ℝ → ℝ) (a b k c m : ℝ)
    (hcont : Continuous fun x => f (z x))
    (h : ∀ t : ℝ, 0 ≤ t → (1 - 2*t)*(a*t + b + k/(t+3)^2) +
      2*t*(1-t)*(a - 2*k/(t+3)^3) + c + m*(1/(t+15)) = f t) :
    angularMean (fun x => f (z x)) = c + m*(sqrt 15/60) := by
  let F := fun x => correction a b k x + c*x + m*polePrimitive x
  have hd (x : ℝ) : HasDerivAt F (f (z x)) x := by
    apply (((dcorrection a b k x).add ((hasDerivAt_id' x).const_mul c)).add
      ((dpole x).const_mul m)).congr_deriv
    simpa using h (z x) (z_nonneg x)
  unfold angularMean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hcont.intervalIntegrable _ _)]
  simp [F, correction, polePrimitive, phase, wave, z, sin_two_pi]
  field_simp


/-- Equation (19), as an equality of an actual real interval integral. -/
theorem angularMean_faa :
    angularMean (fun x => faa (sin x ^ 2)) = meanAA := by
  change angularMean (fun x => faa (z x)) = _
  rw [mean_from_primitive faa 0 (-9/51200) (-30723/6400) (-29183/51200) (15987/1280)]
  · unfold meanAA
    ring
  · unfold faa z
    fun_prop (disch := intro x; positivity)
  · intro t ht
    rw [faa_partial_fractions ht]
    field_simp [show t + 3 ≠ 0 by linarith, show t + 15 ≠ 0 by linarith]
    ring

/-- Equation (20), as an equality of an actual real interval integral. -/
theorem angularMean_fbb :
    angularMean (fun x => fbb (sin x ^ 2)) = meanBB := by
  change angularMean (fun x => fbb (z x)) = _
  rw [mean_from_primitive fbb (25/1024) (-13459/6144) (-231/16) (-3025967/18432) (489845/192)]
  · unfold meanBB
    ring
  · unfold fbb z
    fun_prop (disch := intro x; positivity)
  · intro t ht
    rw [fbb_partial_fractions ht]
    field_simp [show t + 3 ≠ 0 by linarith, show t + 15 ≠ 0 by linarith]
    ring

theorem angularMean_shift {f : ℝ → ℝ} (h : Function.Periodic f (2 * π)) (s : ℝ) :
    angularMean (fun x => f (x+s)) = angularMean f := by
  unfold angularMean
  congr 1
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using h.intervalIntegral_add_eq s 0

/-- The sign reversal under the antipodal map in Lemma 5.2. -/
theorem angularMean_eq_zero_of_half_turn {f : ℝ → ℝ} (h : ∀ x, f (x+π) = -f x) :
    angularMean f = 0 := by
  have periodic : Function.Periodic f (2 * π) := by
    intro x
    rw [show x + 2 * π = (x + π) + π by ring, h, h, neg_neg]
  have he := angularMean_shift periodic π
  simp_rw [h] at he
  unfold angularMean at he ⊢
  rw [intervalIntegral.integral_neg, neg_div] at he
  linarith

/-- The simultaneous half-turn on the equatorial torus used for the mixed terms in Lemma 6.3. -/
theorem torus_mean_zero_of_half_turn {f : ℝ → ℝ → ℝ}
    (per : ∀ x, Function.Periodic (f x) (2*π))
    (h : ∀ x y, f (x+π) (y+π) = -f x y) :
    angularMean (fun x => angularMean (f x)) = 0 := by
  apply angularMean_eq_zero_of_half_turn
  intro x
  rw [← angularMean_shift (per (x+π)) π]
  simp_rw [h]
  simp [angularMean, intervalIntegral.integral_neg, neg_div]

/-- The mean of a real quadratic form along the unit circle is half its trace.
Lemma 8.1 applies this to the two axis evaluations in Appendix A. -/
theorem angularMean_quadratic_form (u v w : ℝ) :
    angularMean (fun x => u * cos x ^ 2 + 2*v*sin x*cos x + w*sin x^2) = (u+w)/2 := by
  let F := fun x => (u+w)/2*x + (u-w)/2*wave x + v*z x
  have hd (x : ℝ) : HasDerivAt F (u * cos x ^ 2 + 2*v*sin x*cos x + w*sin x^2) x := by
    apply ((((hasDerivAt_id' x).const_mul ((u+w)/2)).add
      ((dwave x).const_mul ((u-w)/2))).add ((dz x).const_mul v)).congr_deriv
    rw [Real.cos_sq']
    unfold z wave
    ring
  have hc : Continuous (fun x => u * cos x ^ 2 + 2*v*sin x*cos x + w*sin x^2) := by fun_prop
  unfold angularMean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  simp [F, wave, z, sin_two_pi]

end Petersen.Coefficients
