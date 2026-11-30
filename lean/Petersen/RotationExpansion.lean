import Petersen.Perturbation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! # Left logarithmic derivative of the local rotations in Lemma 6.1

The exponential and derivatives are evaluated in a real Banach algebra. In a
linear representation the product is composition of infinitesimal rotations.
-/

noncomputable section
open NormedSpace Filter
open scoped ContDiff Topology

namespace Petersen.RotationExpansion

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private theorem exp_smooth : ContDiff ℝ ∞ (exp : A → A) :=
  contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

private theorem exp_hessian (a b : A) :
    fderiv ℝ (fderiv ℝ (exp : A → A)) 0 a b = (1/2:ℝ) • (a*b + b*a) := by
  let H := fderiv ℝ (fderiv ℝ (exp : A → A)) 0
  have diag (z : A) : H z z = z*z := by
    have h := (exp_hasFPowerSeriesOnBall (𝕂 := ℝ) (𝔸 := A)).factorial_smul z 2
    rw [iteratedFDeriv_two_apply, expSeries_apply_eq] at h
    norm_num [Nat.factorial, two_smul, ← add_smul, sq] at h
    exact h.symm
  have hs : H a b = H b a := by
    apply exp_smooth.contDiffAt.isSymmSndFDerivAt
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))
  have h := diag (a+b)
  simp only [map_add,ContinuousLinearMap.add_apply,diag, add_mul,mul_add,← hs] at h
  change H a b = _
  linear_combination (norm := module) (1/2 : ℝ) • h

/-- The left-translated differential of exp(s A), in the direction s B.
In Lemma 6.1 the two inputs are L/2 and dL(Z)/2. -/
def omega (a b : A) (s : ℝ) : A :=
  exp (s • (-a)) * (fderiv ℝ (exp : A → A) (s • a) (s • b))

private def quotient (a b : A) (s : ℝ) : A :=
  exp (s • (-a)) * fderiv ℝ (exp : A → A) (s • a) b

omit [CompleteSpace A] in
private theorem omega_eq (a b : A) : omega a b = (fun s : ℝ => s • quotient a b s) := by
  funext s
  simp [omega,quotient]

private theorem quotient_smooth (a b : A) : ContDiff ℝ ∞ (quotient a b) :=
  (exp_smooth.comp (contDiff_id.smul contDiff_const)).mul
    ((exp_smooth.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      ((contDiff_id.smul contDiff_const).prodMk contDiff_const))

@[simp] private theorem quotient_zero (a b : A) : quotient a b 0 = b := by
  simp [quotient, (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).fderiv]

private theorem quotient_deriv (a b : A) :
    HasDerivAt (quotient a b) ((1/2:ℝ) • (b*a-a*b)) 0 := by
  have hd := (exp_smooth (A := A)).fderiv_right (m := ∞) (by simp)
  have hl := ((hd.differentiable (by simp) ((0:ℝ) • a)).hasFDerivAt.comp_hasDerivAt 0
    (by simpa using (hasDerivAt_id (0:ℝ)).smul_const a : HasDerivAt (fun s : ℝ => s • a) a 0))
  have hr := (hasDerivAt_exp_smul_const (-a) (0:ℝ)).mul
    (hl.clm_apply (hasDerivAt_const (0:ℝ) b))
  convert hr using 1
  simp [exp_hessian, (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).fderiv]
  module

@[simp] theorem omega_zero (a b : A) : omega a b 0 = 0 := by simp [omega_eq]

theorem omega_smooth (a b : A) : ContDiff ℝ ∞ (omega a b) := by
  rw [omega_eq]
  exact contDiff_id.smul (quotient_smooth a b)

theorem omega_deriv (a b : A) : deriv (omega a b) 0 = b := by
  rw [omega_eq]
  simpa using ((hasDerivAt_id (0:ℝ)).smul (quotient_deriv a b)).deriv

theorem omega_second (a b : A) : iteratedDeriv 2 (omega a b) 0 = b*a-a*b := by
  have hq := quotient_smooth a b
  have hd (s : ℝ) := (hq.differentiable (by simp) s).hasDerivAt
  have h₁ : deriv (omega a b) = (fun s => quotient a b s + s • deriv (quotient a b) s) := by
    funext s
    rw [omega_eq]
    simpa only [one_smul, id_eq,add_comm] using ((hasDerivAt_id s).smul (hd s)).deriv
  rw [show iteratedDeriv 2 (omega a b) = deriv (deriv (omega a b)) by simp [iteratedDeriv_succ], h₁]
  have hs := (contDiff_infty_iff_deriv.mp hq).2.differentiable (by simp) 0
  have h := ((quotient_deriv a b).add ((hasDerivAt_id (0:ℝ)).smul hs.hasDerivAt)).deriv
  rw [(quotient_deriv a b).deriv] at h
  norm_num [← add_smul] at h
  exact h

end Algebra
end Petersen.RotationExpansion
