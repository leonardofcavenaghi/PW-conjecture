import Petersen.BackgroundMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The change from the normalized coordinates of Appendix A to the sphere atlas -/

noncomputable section
open Real Manifold Metric
open scoped ContDiff RealInnerProductSpace
namespace Petersen.SphereChart

abbrev Orth (p : Sphere₂) := (ℝ ∙ p.val)ᗮ

/-- The sphere chart is centered at the antipode of its pole. -/
private theorem length_add (pole : Sphere₂) (v : Orth pole) :
    ‖-pole.val + v.val‖ = √(1 + ‖v‖^2) := by
  have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hp : ‖pole.val‖ = 1 := mem_sphere_zero_iff_norm.mp pole.property
  rw [← sqrt_sq (norm_nonneg _),norm_add_sq_real]
  simp [ho, hp]

/-- The basis-free form of the paper's normalized chart at the antipode of
`pole`. Each factor is of the form `(p+v)/√(1+|v|²)`. -/
def normalized (pole : Sphere₂) (v : Orth pole) : Sphere₂ :=
  ⟨(√(1+‖v‖^2))⁻¹ • (-pole.val+v.val), by
    rw [mem_sphere_zero_iff_norm,norm_smul,length_add,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (by positivity)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def scale (v : E) : ℝ := 2 / (1+√(1+‖v‖^2))
def transition (v : E) : E := scale v • v

theorem stereographic_normalized (pole : Sphere₂) (v : Orth pole) :
    stereographic (norm_eq_of_mem_sphere pole) (normalized pole v) = transition v := by
  have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hp : inner ℝ pole.val pole.val = 1 := by simp
  rw [stereographic_apply]
  change (2 / (1-inner ℝ pole.val ((√(1+‖v‖^2))⁻¹ • (-pole.val+v.val)))) •
    (Orth pole).orthogonalProjection ((√(1+‖v‖^2))⁻¹ • (-pole.val+v.val)) = _
  simp only [real_inner_smul_right,inner_add_right,inner_neg_right,hp,ho,add_zero,
    map_smul,map_add,map_neg,Submodule.orthogonalProjection_orthogonalComplement_singleton_eq_zero,
    neg_zero,zero_add,Submodule.orthogonalProjection_mem_subspace_eq_self,smul_smul]
  unfold transition scale
  congr 1
  have hr : 0 < √(1+‖v‖^2) := by positivity
  generalize √(1+‖v‖^2) = r at hr ⊢
  field_simp [hr.ne', show 1+r ≠ 0 by linarith, show r+1 ≠ 0 by linarith]
  ring


local instance : Fact (Module.finrank ℝ Cheeger.E₃ = 2+1) := ⟨by simp⟩

/-- The transition into the actual standard chart on the unit sphere. -/
theorem chartAt_normalized (p : Sphere₂) (v : Orth (-p)) :
    chartAt E₂ p (normalized (-p) v) =
      (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere (-p))).repr (transition v) := by
  change (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere (-p))).repr
    (stereographic (norm_eq_of_mem_sphere (-p)) (normalized (-p) v)) = _
  rw [stereographic_normalized]

theorem scale_smooth : ContDiff ℝ ∞ (scale : E → ℝ) := by
  unfold scale
  exact contDiff_const.div (contDiff_const.add ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun x => by positivity))) (fun x => by positivity)

theorem transition_smooth : ContDiff ℝ ∞ (transition : E → E) := scale_smooth.smul contDiff_id

theorem dtransition_zero :
    fderiv ℝ (transition : E → E) 0 = ContinuousLinearMap.id ℝ E := by
  change fderiv ℝ (fun x : E => scale x • id x) 0 = _
  rw [fderiv_fun_smul (scale_smooth.differentiable (by simp) _) differentiableAt_id]
  norm_num [scale]

private theorem even_derivative_zero {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → W} (hf : Differentiable ℝ f) (he : ∀ x, f (-x) = f x) : fderiv ℝ f 0 = 0 := by
  have h := (hf (-0)).hasFDerivAt.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0:E)).fun_neg)
  have he' : (f ∘ fun x => -x) = f := funext he
  rw [he'] at h
  have heq := h.fderiv
  ext v
  have hval := congrArg (fun g : E →L[ℝ] W => g v) heq
  simp only [neg_zero,ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.id_apply,map_neg] at hval
  have hz : (2 : ℝ) • fderiv ℝ f 0 v = 0 := by simpa only [two_smul] using (eq_neg_iff_add_eq_zero.mp hval)
  exact (smul_eq_zero_iff_right (by norm_num : (2:ℝ) ≠ 0)).mp hz

theorem d2_odd_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}
    (hf : ContDiff ℝ ∞ f) (hodd : (f ∘ fun v => -v) = -f) :
    fderiv ℝ (fderiv ℝ f) 0 = 0 := by
  have ht := hf.differentiable (by simp)
  apply even_derivative_zero ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp))
  intro x
  have h := (ht (-x)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).fun_neg)
  rw [hodd] at h
  exact ContinuousLinearMap.ext fun v => by
    have he := congrArg (fun g : E →L[ℝ] E => g v) h.fderiv
    simpa [fderiv_neg] using he.symm

/-- The coordinate change has no quadratic term. -/
theorem d2transition_zero : fderiv ℝ (fderiv ℝ (transition : E → E)) 0 = 0 :=
  d2_odd_zero transition_smooth (by ext v; simp [transition,scale])

end Petersen.SphereChart
