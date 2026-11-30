import Petersen.AngularVariation
import Petersen.RelativeExtension
import Petersen.CoefficientIntegrals
import Mathlib.Analysis.Calculus.MeanValue

/-! # The even relative-angle corrections of Section 5 -/

noncomputable section
open Real Function MeasureTheory Manifold
open scoped ContDiff
namespace Petersen.RelativeCorrection

local notation "T" => (2 * Real.pi)
local notation "mean" => Coefficients.angularMean

private def centered (f : ℝ → ℝ) (x : ℝ) := f x - mean f
private def primitive (f : ℝ → ℝ) (x : ℝ) := ∫ t in 0..x, f t

private theorem centered_integral {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x in 0..T, centered f x = 0 := by
  unfold centered
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
  simp [Coefficients.angularMean, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

private theorem primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) ∧ deriv (primitive f) = f := by
  have hd (x : ℝ) : HasDerivAt (primitive f) (f x) x := (hf.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have he : deriv (primitive f) = f := funext fun x => (hd x).deriv
  exact ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, he.symm ▸ hf⟩, he⟩

private theorem primitive_periodic {f : ℝ → ℝ} (hf : Continuous f) (hp : Periodic f T)
    (hm : ∫ x in 0..T, f x = 0) : Periodic (primitive f) T := by
  intro x
  simpa [primitive, hm] using hp.intervalIntegral_add_eq_add 0 x hf.intervalIntegrable

private theorem periodic_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f T)
    (hm : ∫ x in 0..T, f x = 0) :
    ∃ v, ContDiff ℝ ∞ v ∧ Periodic v T ∧ (∫ x in 0..T, v x) = 0 ∧ deriv v = f := by
  obtain ⟨hs,hd⟩ := primitive_smooth hf
  have hper := primitive_periodic hf.continuous hp hm
  refine ⟨centered (primitive f), hs.sub contDiff_const, fun x => congrArg (· - mean _) (hper x),
    centered_integral hs.continuous, ?_⟩
  funext x
  exact ((hs.differentiable (by simp) x).hasDerivAt.sub_const _).deriv.trans (congrFun hd x)

private theorem zero_of_even_zero_second {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ∀ x, f (-x) = f x) (h₂ : ∀ x, deriv (deriv f) x = 0) (hm : mean f = 0) :
    f = 0 := by
  have hd := hf.differentiable (by simp)
  have hds := (contDiff_infty_iff_deriv.mp hf).2
  have hn := (hd (-0)).hasDerivAt.comp 0 (hasDerivAt_neg (0:ℝ))
  have hrefl : (f ∘ fun x : ℝ => -x) = f := funext he
  rw [hrefl] at hn
  have hre := hn.deriv
  simp only [neg_zero, mul_neg_one] at hre
  have hzero : deriv f 0 = 0 := by linarith
  have hc x := is_const_of_deriv_eq_zero (hds.differentiable (by simp)) h₂ x 0
  have hconst : f = fun _ => f 0 := funext fun x =>
    is_const_of_deriv_eq_zero hd (fun y => (hc y).trans hzero) x 0
  have h0 : f 0 = 0 := by
    unfold Coefficients.angularMean at hm
    conv at hm => lhs; arg 1; rw [hconst]
    simpa [smul_eq_mul, Real.pi_ne_zero] using hm
  simpa [h0] using hconst

/-- The relative-angle correction equation has a unique smooth, even, periodic solution with zero
angular mean. Substitution into the angular curvature operator gives the
constant angular average. -/
theorem existsUnique_even_correction {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hp : Periodic F T) (hE : ∀ x, F (-x) = F x) :
    ∃! f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Periodic f T ∧ (∀ x, f (-x) = f x) ∧
      mean f = 0 ∧ ∀ x, -(2*(1+2*t)^2)⁻¹ * iteratedDeriv 2 f x = mean F - F x := by
  let k := 2 * (1+2*t)^2
  have hk : k ≠ 0 := by dsimp [k]; positivity
  let g := fun x => k * centered F x
  have hgs : ContDiff ℝ ∞ g := contDiff_const.mul (hF.sub contDiff_const)
  have hgp : Periodic g T := fun x => congrArg (fun v => k * (v - mean F)) (hp x)
  have hgm : (∫ x in 0..T, g x) = 0 := by simp [g, intervalIntegral.integral_const_mul, centered_integral hF.continuous]
  obtain ⟨v,hv,hvp,hvm,hdv⟩ := periodic_primitive hgs hgp hgm
  obtain ⟨w,hw,hwp,_,hdw⟩ := periodic_primitive hv hvp hvm
  let e := fun x => (w x + w (-x)) / 2
  have hes : ContDiff ℝ ∞ e := (hw.add (hw.comp contDiff_neg)).div_const 2
  have hep : Periodic e T := fun x => by
    simp only [e, hwp x, neg_add]
    rw [← sub_eq_add_neg, hwp.sub_eq]
  have he' x : HasDerivAt e ((v x - v (-x))/2) x := by
    have hwd y : HasDerivAt w (v y) y := hdw ▸ (hw.differentiable (by simp) y).hasDerivAt
    convert ((hwd x).add ((hwd (-x)).comp x (hasDerivAt_neg x))).div_const 2 using 1
    simp [sub_eq_add_neg]
  let f := centered e
  have hs : ContDiff ℝ ∞ f := hes.sub contDiff_const
  have heven x : f (-x) = f x := by simp [f, centered, e, add_comm]
  have hm : mean f = 0 := by simp [f, Coefficients.angularMean, centered_integral hes.continuous]
  have hf' : deriv f = fun x => (v x - v (-x))/2 := funext fun x => ((he' x).sub_const _).deriv
  have hf'' x : deriv (deriv f) x = g x := by
    have hvd y : HasDerivAt v (g y) y := hdv ▸ (hv.differentiable (by simp) y).hasDerivAt
    rw [hf']
    have h := ((hvd x).sub ((hvd (-x)).comp x (hasDerivAt_neg x))).div_const 2
    simpa [Function.comp_def, g, centered, hE] using h.deriv
  have heq x : -k⁻¹ * iteratedDeriv 2 f x = mean F - F x := by
    rw [show iteratedDeriv 2 f = deriv (deriv f) by simp [iteratedDeriv_succ], hf'']
    dsimp [g, centered]
    field_simp; ring
  refine ⟨f, ⟨hs, fun x => congrArg (· - mean e) (hep x), heven, hm, heq⟩, ?_⟩
  rintro f' ⟨hs',_,heven',hm',heq'⟩
  have hdsub : deriv (fun x => f' x - f x) = fun x => deriv f' x - deriv f x :=
    funext fun x => deriv_sub (hs'.differentiable (by simp) x) (hs.differentiable (by simp) x)
  have h₂ x : deriv (deriv (fun x => f' x - f x)) x = 0 := by
    rw [hdsub, deriv_fun_sub ((contDiff_infty_iff_deriv.mp hs').2.differentiable (by simp) x)
      ((contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp) x)]
    apply sub_eq_zero.mpr
    have h := (heq' x).trans (heq x).symm
    apply mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hk))
    simpa [iteratedDeriv_succ, k] using h
  have hms : mean (fun x => f' x - f x) = 0 := by
    unfold Coefficients.angularMean at *
    rw [intervalIntegral.integral_sub (hs'.continuous.intervalIntegrable _ _) (hs.continuous.intervalIntegrable _ _),
      sub_div, hm, hm', sub_self]
  have he₀ := zero_of_even_zero_second (hs'.sub hs) (fun x => by rw [heven',heven]) h₂ hms
  exact funext fun x => sub_eq_zero.mp (congrFun he₀ x)

/-- A globally smooth correction whose angular contribution on each common
great circle converts the given quadratic coefficient to its angular mean. -/
theorem global_correction {t : ℝ} (ht : 0 < t) {F : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hp : Periodic F T) (hE : ∀ x, F (-x) = F x) :
    ∃ (f : ℝ → ℝ) (g : Total → ℝ), mean f = 0 ∧ ContMDiff totalModel 𝓘(ℝ) ∞ g ∧
      (∀ (p : Total) (δ : ℝ), RelativeExtension.relativeCos p = cos δ → g p = f δ) ∧
      ∀ p : ℝ × ℝ, F (p.2-p.1) + Fourier.realCorrection t (fun x => f (x.2-x.1)) p = mean F := by
  obtain ⟨f,⟨hs,hper,he,hm,hODE⟩,_⟩ := existsUnique_even_correction ht hF hp hE
  refine ⟨f,RelativeExtension.extend f,hm,RelativeExtension.extend_smooth hs hper he,
    fun _ _ => RelativeExtension.extend_eq_of_relativeCos hper he, ?_⟩
  intro p
  rw [AngularVariation.relative_angle t f (hs.of_le (by decide)), hODE]
  ring

end Petersen.RelativeCorrection
