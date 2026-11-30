import Petersen.NormalMinimum

/-! # Detecting transverse rank from a nondegenerate background Hessian -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen

variable {W Y V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An injective background Hessian on a candidate transverse slice forces
its normal-coordinate derivative to be injective. The ambient differential
vanishes along the zero section, so tangential velocities lie in the kernel
of the ambient Hessian. -/
theorem transverse_normal_rank {u : Y × V → ℝ} {b : W → Y} {k : W → V}
    (hu : ContDiffAt ℝ ∞ u (b 0,0)) (hb : ContDiffAt ℝ ∞ b 0) (hk : ContDiffAt ℝ ∞ k 0)
    (hk₀ : k 0=0) (hflat : ∀ᶠ y in 𝓝 (b 0), fderiv ℝ u (y,0)=0)
    (hess : Function.Injective (fderiv ℝ (fderiv ℝ (fun w => u (b w,k w))) 0)) :
    Function.Injective (fderiv ℝ k 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let F := fun w : W => (b w,k w)
  let G := fun w : W => (b w,(0:V))
  have he : F 0=G 0 := Prod.ext rfl hk₀
  have hF : ContDiffAt ℝ ∞ F 0 := hb.prodMk hk
  have hG : ContDiffAt ℝ ∞ G 0 := hb.prodMk contDiffAt_const
  have hdF := (hb.differentiableAt (by simp)).hasFDerivAt.prodMk (hk.differentiableAt (by simp)).hasFDerivAt
  have hdG := (hb.differentiableAt (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const (0:V) (0:W))
  have hvel : fderiv ℝ F 0 v=fderiv ℝ G 0 v := by
    change fderiv ℝ (fun w => (b w,k w)) 0 v=fderiv ℝ (fun w => (b w,(0:V))) 0 v
    rw [hdF.fderiv,hdG.fderiv]
    exact Prod.ext rfl hv
  let D := fderiv ℝ u
  have hDu : ContDiffAt ℝ ∞ D (G 0) := hu.fderiv_right (m:=∞) (by simp)
  have hD₀ : D (F 0)=0 := he ▸ hflat.self_of_nhds
  have hDF := (he ▸ hDu : ContDiffAt ℝ ∞ D (F 0)).differentiableAt (by simp)
  have hDG := hDu.differentiableAt (by simp)
  have hzero : D ∘ G =ᶠ[𝓝 0] (fun _ => 0) := hb.continuousAt.tendsto.eventually hflat
  have hDFv : fderiv ℝ (D ∘ F) 0 v=0 := by
    rw [fderiv_comp 0 hDF (hF.differentiableAt (by simp)),ContinuousLinearMap.comp_apply,hvel,he]
    have eq₁ := fderiv_comp 0 hDG (hG.differentiableAt (by simp))
    change (fderiv ℝ D (G 0) ∘L fderiv ℝ G 0) v=0
    rw [←eq₁,hzero.fderiv_eq,(hasFDerivAt_const _ _).fderiv,ContinuousLinearMap.zero_apply]
  have hDcomp := hDF.comp 0 (hF.differentiableAt (by simp))
  have hF' := (hF.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hprod := hDcomp.hasFDerivAt.clm_comp hF'.hasFDerivAt
  have hgerm : fderiv ℝ (u ∘ F) =ᶠ[𝓝 0] fun w => (D ∘ F) w ∘L fderiv ℝ F w := by
    have hu' := (hu.of_le (show 1≤∞ by simp)).eventually (by decide : (1 : WithTop ℕ∞) ≠ ∞)
    have hFreg := (hF.of_le (show 1≤∞ by simp)).eventually (by decide : (1 : WithTop ℕ∞) ≠ ∞)
    change ∀ᶠ y in 𝓝 (G 0), ContDiffAt ℝ 1 u y at hu'
    filter_upwards [hF.continuousAt.tendsto.eventually (he ▸ hu'),hFreg] with w hw hFw
    exact fderiv_comp w (hw.differentiableAt (by decide)) (hFw.differentiableAt (by decide))
  apply (injective_iff_map_eq_zero _).mp hess
  change fderiv ℝ (fderiv ℝ (u ∘ F)) 0 v=0
  rw [hgerm.fderiv_eq,hprod.fderiv]
  ext x
  change (D (F 0)) ((fderiv ℝ (fderiv ℝ F) 0 v) x) + (fderiv ℝ (D ∘ F) 0 v) ((fderiv ℝ F 0) x)=0
  simp [hD₀,hDFv]

end Petersen
