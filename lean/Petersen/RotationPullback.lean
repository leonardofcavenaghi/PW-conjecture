import Petersen.RotationExpansion
import Petersen.SmoothBackground
import Mathlib.Analysis.Calculus.MeanValue

/-! # Pullback by the point-dependent diagonal rotation in Lemma 6.1 -/

noncomputable section
open NormedSpace Matrix
open scoped Matrix ContDiff
namespace Petersen.RotationExpansion

section Action
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "EndE" => E →L[ℝ] E

/-- Point-dependent action of the exponential of a linear operator. -/
def act (L : E → EndE) (s : ℝ) (p : E) : E := exp (s • L p) p

/-- The translated differential, expressed in the fixed tangent space. -/
def translated (a b : EndE) (p X : E) (s : ℝ) : E := X + omega a b s p

/-- Exact formula for the spatial differential, before expansion in the parameter. -/
theorem fderiv_act {L : E → EndE} {p : E} (hL : DifferentiableAt ℝ L p) (s : ℝ) (X : E) :
    fderiv ℝ (act L s) p X = exp (s • L p) (translated (L p) (fderiv ℝ L p X) p X s) := by
  let e := exp (s • L p)
  let e' := exp (s • -L p)
  have hinv : e * e' = 1 := by
    dsimp [e,e']
    rw [smul_neg, ← exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.refl _).neg_right (by simp [NormedSpace.expSeries_radius_eq_top]) (by simp [NormedSpace.expSeries_radius_eq_top]), add_neg_cancel,exp_zero]
  have hd := ((exp_analytic (𝕂 := ℝ) (s • L p)).differentiableAt.hasFDerivAt.comp p
    (hL.hasFDerivAt.const_smul s)).clm_apply (hasFDerivAt_id p)
  change fderiv ℝ (fun y => ((exp ∘ (s • L)) y) (id y)) p X = _
  rw [hd.fderiv]
  change e X + (fderiv ℝ exp (s • L p) (s • fderiv ℝ L p X)) p =
    e (X + e' ((fderiv ℝ exp (s • L p) (s • fderiv ℝ L p X)) p))
  rw [map_add]
  congr 1
  exact (congrArg (fun d : EndE => d ((fderiv ℝ exp (s • L p) (s • fderiv ℝ L p X)) p)) hinv).symm

private theorem translated_smooth (a b : EndE) (p X : E) : ContDiff ℝ ∞ (translated a b p X) :=
  contDiff_const.add ((omega_smooth a b).clm_apply contDiff_const)

@[simp] theorem translated_zero (a b : EndE) (p X : E) : translated a b p X 0 = X := by
  simp [translated]

private theorem translated_deriv_at (a b : EndE) (p X : E) (s : ℝ) :
    HasDerivAt (translated a b p X) (deriv (omega a b) s p) s := by
  unfold translated
  simpa only [map_zero,add_zero] using ((((omega_smooth a b).differentiable (by simp) s).hasDerivAt.clm_apply
    (hasDerivAt_const s p)).const_add X)

theorem translated_deriv (a b : EndE) (p X : E) :
    deriv (translated a b p X) 0 = b p := (translated_deriv_at a b p X 0).deriv.trans
      (congrArg (fun d : EndE => d p) (omega_deriv a b))

theorem translated_second (a b : EndE) (p X : E) :
    iteratedDeriv 2 (translated a b p X) 0 = (b*a-a*b) p := by
  have h₁ : deriv (translated a b p X) = fun s => deriv (omega a b) s p :=
    funext fun s => (translated_deriv_at a b p X s).deriv
  have hs := ((contDiff_infty_iff_deriv.mp (omega_smooth a b)).2.differentiable (by simp) 0).hasDerivAt
  rw [show iteratedDeriv 2 (translated a b p X) = deriv (deriv (translated a b p X)) by simp [iteratedDeriv_succ],h₁]
  have h := (hs.clm_apply (hasDerivAt_const (0:ℝ) p)).deriv
  have h₂ := omega_second a b
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h₂
  simpa only [map_zero,add_zero,h₂] using h

omit [CompleteSpace E] in
private theorem bilinear_deriv (g : E →L[ℝ] E →L[ℝ] ℝ) {f₁ f₂ : ℝ → E} {x y : E} {s : ℝ}
    (hx : HasDerivAt f₁ x s) (hy : HasDerivAt f₂ y s) :
    HasDerivAt (fun s => g (f₁ s) (f₂ s)) (g x (f₂ s) + g (f₁ s) y) s :=
  (g.hasFDerivAt.comp_hasDerivAt s hx).clm_apply hy

omit [CompleteSpace E] in
/-- Calculus product rule on the two pushed-forward vectors, including the mixed product. -/
private theorem bilinear_second (g : E →L[ℝ] E →L[ℝ] ℝ) {f₁ f₂ : ℝ → E}
    (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    iteratedDeriv 2 (fun s => g (f₁ s) (f₂ s)) 0 =
      g (iteratedDeriv 2 f₁ 0) (f₂ 0) + 2*g (deriv f₁ 0) (deriv f₂ 0) +
        g (f₁ 0) (iteratedDeriv 2 f₂ 0) := by
  have hd₁ := h₁.differentiable (by simp)
  have hd₂ := h₂.differentiable (by simp)
  have hder : deriv (fun s => g (f₁ s) (f₂ s)) = fun s =>
      g (deriv f₁ s) (f₂ s) + g (f₁ s) (deriv f₂ s) :=
    funext fun s => (bilinear_deriv g (hd₁ s).hasDerivAt (hd₂ s).hasDerivAt).deriv
  have h := ((bilinear_deriv g ((contDiff_infty_iff_deriv.mp h₁).2.differentiable (by simp) 0).hasDerivAt
    (hd₂ 0).hasDerivAt).add (bilinear_deriv g (hd₁ 0).hasDerivAt
    ((contDiff_infty_iff_deriv.mp h₂).2.differentiable (by simp) 0).hasDerivAt)).deriv
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,hder]
  convert h using 1
  ring

/-- Factorial-normalized first and second coefficients of the pairing in the translated frame. -/
theorem translated_metric_coefficients (g : E →L[ℝ] E →L[ℝ] ℝ) (p X Y : E)
    (a b c : EndE) :
    let φ := fun s => g (translated a b p X s) (translated a c p Y s)
    deriv φ 0 = g (b p) Y + g X (c p) ∧
    iteratedDeriv 2 φ 0 / 2 = g (b p) (c p) +
      (g ((b*a-a*b) p) Y + g X ((c*a-a*c) p))/2 := by
  have h₁ := (bilinear_deriv g ((translated_smooth a b p X).differentiable (by simp) 0).hasDerivAt
    ((translated_smooth a c p Y).differentiable (by simp) 0).hasDerivAt).deriv
  have h₂ := bilinear_second g (translated_smooth a b p X) (translated_smooth a c p Y)
  simp only [translated_zero,translated_deriv,translated_second] at h₁ h₂
  refine ⟨h₁,?_⟩
  dsimp only
  rw [h₂]
  ring

end Action
end Petersen.RotationExpansion
