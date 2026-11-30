import Petersen.DiagonalRotation

/-! # Restriction of the local rotation to the actual sphere product

The embedding differential identifies the derivatives and metric pairings of
the manifold pullback with the ambient formulas in `DiagonalRotation`.
-/

noncomputable section
open NormedSpace Matrix Manifold
open scoped ContDiff Matrix
namespace Petersen.RotationExpansion
local notation "T" => Background.Total
local notation "V" => Background.Vec

private theorem sphere_mem {x : V} (h : x ⬝ᵥ x = 1) :
    Cheeger.coords.symm x ∈ Metric.sphere (0 : Cheeger.E₃) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
  have hh : ∑ i, ‖(Cheeger.coords.symm x) i‖^2 = (1:ℝ) := by
    simpa [Cheeger.coords, Real.norm_eq_abs, sq_abs, sq, dotProduct] using h
  rw [hh,Real.sqrt_one]

private theorem act_unit (L : T → V) (s : ℝ) (p : Petersen.Total) :
    let q := act (axisField L) s (Cheeger.ambientPoint p)
    q.1 ⬝ᵥ q.1 = 1 ∧ q.2 ⬝ᵥ q.2 = 1 := by
  dsimp only [act,axisField]
  rw [smul_smul, exp_generator]
  change (exp (_ : V →L[ℝ] V) (Cheeger.point p.1)) ⬝ᵥ (exp (_ : V →L[ℝ] V) (Cheeger.point p.1)) = 1 ∧
    (exp (_ : V →L[ℝ] V) (Cheeger.point p.2)) ⬝ᵥ (exp (_ : V →L[ℝ] V) (Cheeger.point p.2)) = 1
  exact ⟨(dot_rotation _ _ _ _).trans (Cheeger.point_unit _),
    (dot_rotation _ _ _ _).trans (Cheeger.point_unit _)⟩

/-- The point-dependent diagonal rotation as a self-map of S² × S². -/
def sphereAct (L : T → V) (s : ℝ) (p : Petersen.Total) : Petersen.Total :=
  let q := act (axisField L) s (Cheeger.ambientPoint p)
  (⟨Cheeger.coords.symm q.1,sphere_mem (act_unit L s p).1⟩,
    ⟨Cheeger.coords.symm q.2,sphere_mem (act_unit L s p).2⟩)

theorem ambient_sphereAct (L : T → V) (s : ℝ) (p : Petersen.Total) :
    Cheeger.ambientPoint (sphereAct L s p) = act (axisField L) s (Cheeger.ambientPoint p) :=
  Prod.ext (Cheeger.coords.apply_symm_apply _) (Cheeger.coords.apply_symm_apply _)

private theorem ambient_act_smooth {L : T → V} (hL : ContDiff ℝ ∞ L) (s : ℝ) :
    ContDiff ℝ ∞ (act (axisField L) s) := by
  have he : ContDiff ℝ ∞ (exp : (T →L[ℝ] T) → (T →L[ℝ] T)) :=
    contDiff_iff_contDiffAt.mpr fun y => (exp_analytic (𝕂 := ℝ) y).contDiffAt
  exact (he.comp (((generator.contDiff.comp hL).const_smul (1/2:ℝ)).const_smul s)).clm_apply contDiff_id

theorem sphereAct_smooth {L : T → V} (hL : ContDiff ℝ ∞ L) (s : ℝ) :
    ContMDiff totalModel totalModel ∞ (sphereAct L s) := by
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have h := (ambient_act_smooth hL s).contMDiff.comp Cheeger.ambientPoint_smooth
  have h₁ := Cheeger.coords.symm.toContinuousLinearMap.contMDiff.comp <|
    (ContinuousLinearMap.fst ℝ V V).contMDiff.comp h
  have h₂ := Cheeger.coords.symm.toContinuousLinearMap.contMDiff.comp <|
    (ContinuousLinearMap.snd ℝ V V).contMDiff.comp h
  exact (h₁.codRestrict_sphere (n := 2) (fun p => sphere_mem (act_unit L s p).1)).prodMk
    (h₂.codRestrict_sphere (n := 2) (fun p => sphere_mem (act_unit L s p).2))

theorem sphereAct_differential {L : T → V} (hL : ContDiff ℝ ∞ L) (s : ℝ) (p : Petersen.Total)
    (X : TangentSpace totalModel p) :
    Cheeger.ambientD (sphereAct L s p) (mfderiv totalModel totalModel (sphereAct L s) p X) =
      fderiv ℝ (act (axisField L) s) (Cheeger.ambientPoint p) (Cheeger.ambientD p X) := by
  have heq : Cheeger.ambientPoint ∘ sphereAct L s = act (axisField L) s ∘ Cheeger.ambientPoint :=
    funext (ambient_sphereAct L s)
  have h : mfderiv totalModel 𝓘(ℝ,T) (Cheeger.ambientPoint ∘ sphereAct L s) p =
      mfderiv totalModel 𝓘(ℝ,T) (act (axisField L) s ∘ Cheeger.ambientPoint) p := by rw [heq]
  rw [mfderiv_comp p (Cheeger.ambientPoint_smooth.mdifferentiable (by simp) _)
    ((sphereAct_smooth hL s).mdifferentiable (by simp) _),
    mfderiv_comp p ((ambient_act_smooth hL s).contMDiff.mdifferentiable (by simp) _)
      (Cheeger.ambientPoint_smooth.mdifferentiable (by simp) _),
    Cheeger.ambientD_eq,Cheeger.ambientD_eq,mfderiv_eq_fderiv] at h
  exact congrArg (fun d : E₄ →L[ℝ] T => d X) h

/-- The coefficients computed by `pullback_coefficients` are those of the
actual sphere-product metric pulled back by the manifold differential. -/
theorem sphere_pullback_eq {L : T → V} (hL : ContDiff ℝ ∞ L) {t : ℝ} (ht : 0<t)
    (p : Petersen.Total) (X Y : TangentSpace totalModel p) :
    (fun s => (Cheeger.totalMetric ht).inner (sphereAct L s p)
      (mfderiv totalModel totalModel (sphereAct L s) p X) (mfderiv totalModel totalModel (sphereAct L s) p Y)) =
      pullback L ht (Cheeger.ambientPoint p) (Cheeger.ambientD p X) (Cheeger.ambientD p Y) := by
  funext s
  simp only [Cheeger.totalMetric_inner,Cheeger.totalPair,ambient_sphereAct,sphereAct_differential hL,pullback]

end Petersen.RotationExpansion
