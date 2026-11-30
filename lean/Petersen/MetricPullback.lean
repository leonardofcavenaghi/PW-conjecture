import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Pullback of a smooth field of bilinear forms by an immersion -/

noncomputable section
namespace Petersen

open Bundle Manifold Set Filter Topology ContinuousLinearMap Bornology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive quadratic forms on a finite dimensional real space have bounded
open unit balls, as required by `ContMDiffRiemannianMetric`. -/
theorem bounded_unit_quad [FiniteDimensional ℝ E] (g : E →L[ℝ] E →L[ℝ] ℝ)
    (hg : ∀ v ≠ 0, 0 < g v v) : IsVonNBounded ℝ {v : E | g v v < 1} := by
  rw [NormedSpace.isVonNBounded_iff']
  by_cases hS : (Metric.sphere (0 : E) 1).Nonempty
  · have hcont : Continuous (fun x : E => g x x) := g.continuous.clm_apply continuous_id
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS hcont.continuousOn
    have hu' : u ≠ 0 := by
      intro he
      simp [he] at hu
    have hc := hg u hu'
    refine ⟨max 1 (g u u)⁻¹, ?_⟩
    intro x hx
    by_cases hn : ‖x‖ ≤ 1
    · exact hn.trans (le_max_left _ _)
    · have hp : 0 < ‖x‖ := by linarith
      have hux : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hp.ne']
      have H := hmin hux
      change g u u ≤ g (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) at H
      simp only [map_smul, smul_apply, smul_eq_mul] at H
      change g x x < 1 at hx
      apply le_trans _ (le_max_right _ _)
      rw [le_inv_comm₀ hp hc]
      apply le_of_lt
      field_simp [hp.ne'] at H ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hn)) (mul_nonneg hp.le hc.le)]
  · refine ⟨1, fun x _ => ?_⟩
    by_contra hn
    have hp : 0 < ‖x‖ := by linarith
    exact hS ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hp.ne']⟩

section Pullback

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def pullbackPair (g : F →L[ℝ] F →L[ℝ] ℝ) (d : E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] ℝ :=
  g.bilinearComp d d

set_option backward.isDefEq.respectTransparency false in
/-- A smooth ambient two-tensor composed with the differential gives a
smooth bilinear form section of the actual tangent bundle. -/
theorem contMDiff_pullback_pair {f : M → F} (hf : ContMDiff I 𝓘(ℝ,F) ∞ f)
    {g : M → F →L[ℝ] F →L[ℝ] ℝ} (hg : ContMDiff I 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞ g) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun p : M => TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) p
        (pullbackPair (E := E) (F := F) (g p) (mfderiv I 𝓘(ℝ,F) f p))) := by
  intro x
  rw [contMDiffAt_section]
  let D := inTangentCoordinates I 𝓘(ℝ,F) id f (mfderiv I 𝓘(ℝ,F) f) x
  have hD : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] F) ∞ D x := (hf x).mfderiv_const (by simp)
  have hcomp : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p => (g p).bilinearComp (D p) (D p)) x := by
    have h₁ := (hg x).clm_comp hD
    have h₂ := ((flipₗᵢ ℝ E F ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff
      |>.contMDiffAt.comp x h₁).clm_comp hD
    apply ContMDiffAt.comp (g := (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap) x _ h₂
    exact ContinuousLinearMap.contMDiffAt _
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
  ext v w
  rw [hom_trivializationAt_apply, inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  simp [D, inTangentCoordinates, inCoordinates, Trivialization.symmL_apply, pullbackPair]
  rfl

end Pullback
end Petersen
