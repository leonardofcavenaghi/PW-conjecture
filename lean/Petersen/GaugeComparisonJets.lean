import Petersen.GaugeComparisonStationary
import Petersen.LocalComparison
import Petersen.FlatCoordinates

/-! # Metric variations and spatial derivatives in the local gauge comparison

The Christoffel and principal curvature expressions are linear differential
operators in the metric. Their first two derivatives in the deformation
parameter commute with all of the spatial differentiations.
-/

noncomputable section
open scoped ContDiff
namespace Petersen.GaugeComparison
open FlatCoordinates LocalComparison

abbrev Space := ℝ × E₄
abbrev Form := E₄ →L[ℝ] E₄ →L[ℝ] ℝ
abbrev Family := Space → Form

def d {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (A : Space) (f : Space → W) (p : Space) :=
  fderiv ℝ f p A

@[fun_prop] theorem d_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Space → W} (hf : ContDiff ℝ ∞ f) (A : Space) : ContDiff ℝ ∞ (d A f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem dd {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Space → W} (hf : ContDiff ℝ ∞ f) (A B p : Space) :
    d A (d B f) p = fderiv ℝ (fderiv ℝ f) p A B :=
  congrArg (fun g : Space →L[ℝ] W => g A) <|
    ((ContinuousLinearMap.apply ℝ W B).hasFDerivAt.comp p
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p).hasFDerivAt).fderiv

theorem d_comm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : Space → W} (hf : ContDiff ℝ ∞ f) (A B : Space) : d A (d B f) = d B (d A f) := by
  funext p
  rw [dd hf,dd hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp; decide) _ _

def timeD (G : Family) : Family := d (1,0) G

def slice (G : Family) (s : ℝ) : ChartTensor := fun x a b => G (s,x) a b

theorem slice_smooth {G : Family} (hg : ContDiff ℝ ∞ G) (s : ℝ) : SmoothComponents (slice G s) :=
  fun _ _ => ((hg.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const).clm_apply contDiff_const

/-- Spatial linear differential expressions in evaluations of the metric. -/
inductive Expression
  | entry (a b : E₄)
  | space (a : E₄) (f : Expression)
  | add (f g : Expression)
  | scale (r : ℝ) (f : Expression)

namespace Expression
def eval : Expression → Family → Space → ℝ
  | .entry a b, G => fun p => G p a b
  | .space a e, G => d (0,a) (e.eval G)
  | .add e f, G => fun p => e.eval G p + f.eval G p
  | .scale r e, G => fun p => r * e.eval G p

def spatial : Expression → ChartTensor → E₄ → ℝ
  | .entry a b, G => fun x => G x a b
  | .space a e, G => direction a (e.spatial G)
  | .add e f, G => fun p => e.spatial G p + f.spatial G p
  | .scale r e, G => fun p => r * e.spatial G p

@[fun_prop] theorem smooth (e : Expression) {G : Family} (hg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (e.eval G) := by
  induction e with
  | entry a b => exact (hg.clm_apply contDiff_const).clm_apply contDiff_const
  | space _ _ ih => exact d_smooth ih _
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale _ _ ih => exact contDiff_const.mul ih

theorem eval_slice (e : Expression) {G : Family} (hg : ContDiff ℝ ∞ G) (s : ℝ) (x : E₄) :
    e.spatial (slice G s) x = e.eval G (s,x) := by
  induction e generalizing x with
  | entry => rfl
  | add _ _ h₁ h₂ => simp only [spatial,eval,h₁,h₂]
  | scale _ _ ih => simp only [spatial,eval,ih]
  | space a f ih =>
    simp only [spatial,eval,funext ih]
    exact congrArg (fun g : E₄ →L[ℝ] ℝ => g a) <|
      (((f.smooth hg).differentiable (by simp) (s,x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right s x)).fderiv

theorem time_commutes (e : Expression) {G : Family} (hg : ContDiff ℝ ∞ G) :
    d (1,0) (e.eval G) = e.eval (timeD G) := by
  induction e with
  | entry a b =>
    funext p
    have h := (((hg.differentiable (by simp) p).hasFDerivAt.clm_apply
      (hasFDerivAt_const a p)).clm_apply (hasFDerivAt_const b p)).fderiv
    simpa [d,eval,timeD] using congrArg (fun J : Space →L[ℝ] ℝ => J (1,0)) h
  | space a e ih => rw [eval, d_comm (e.smooth hg), ih]; rfl
  | add e f h₁ h₂ =>
    funext p
    change fderiv ℝ (fun q => e.eval G q + f.eval G q) p (1,0) = _
    rw [fderiv_fun_add ((e.smooth hg).differentiable (by simp) p) ((f.smooth hg).differentiable (by simp) p)]
    exact congrArg₂ (·+·) (congrFun h₁ p) (congrFun h₂ p)
  | scale r e ih =>
    funext p
    change fderiv ℝ (fun q => r * e.eval G q) p (1,0) = _
    rw [fderiv_const_mul ((e.smooth hg).differentiable (by simp) p)]
    exact congrArg (r*·) (congrFun ih p)

theorem parameter_deriv (e : Expression) {G : Family} (hg : ContDiff ℝ ∞ G) (s : ℝ) (x : E₄) :
    HasDerivAt (fun t => e.spatial (slice G t) x) (e.spatial (slice (timeD G) s) x) s := by
  have hg' : ContDiff ℝ ∞ (timeD G) := d_smooth hg _
  simp only [e.eval_slice hg,e.eval_slice hg', ← e.time_commutes hg]
  have ht : HasDerivAt (fun t : ℝ => (t,x)) (1,0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  exact ((e.smooth hg).differentiable (by simp) (s,x)).hasFDerivAt.comp_hasDerivAt s ht

theorem parameter_second (e : Expression) {G : Family} (hg : ContDiff ℝ ∞ G) (s : ℝ) (x : E₄) :
    iteratedDeriv 2 (fun t => e.spatial (slice G t) x) s = e.spatial (slice (timeD (timeD G)) s) x := by
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,funext fun t => (e.parameter_deriv hg t x).deriv]
  exact (e.parameter_deriv (d_smooth hg _) s x).deriv

def gamma (a b c : E₄) := scale (1/2) <| add (add (space a (entry b c)) (space b (entry a c)))
  (scale (-1) (space c (entry a b)))

def mixedExpression (a b c e : E₄) := scale (1/2) <|
  add (add (space b (space c (entry a e))) (space a (space e (entry b c))))
    (scale (-1) (add (space b (space e (entry a c))) (space a (space c (entry b e)))))

def principal (a b : E₄) := add (space a (space b (entry a b)))
  (scale (-1/2) (add (space a (space a (entry b b))) (space b (space b (entry a a)))))

theorem gamma_eval (G : ChartTensor) (x a b c : E₄) :
    (gamma a b c).spatial G x = christoffel G x a b c := by simp [gamma,spatial,christoffel]; ring

theorem mixed_eval (G : ChartTensor) (x a b c e : E₄) :
    (mixedExpression a b c e).spatial G x = principalMixed G x a b c e := by
  simp [mixedExpression,spatial,principalMixed]; ring

theorem principal_eval (G : ChartTensor) (x a b : E₄) :
    (principal a b).spatial G x = principalCurvature G x a b := by
  simp [principal,spatial,principalCurvature]; ring
end Expression
end Petersen.GaugeComparison
