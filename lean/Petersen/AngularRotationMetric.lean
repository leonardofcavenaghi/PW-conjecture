import Petersen.RotationAngularZero

/-! # The smooth rotating reference family in the parallel angular chart -/

noncomputable section
open Manifold NormedSpace Filter Topology
open scoped ContDiff
namespace Petersen.RotationExpansion
open SphereChart FlatCoordinates GaugeComparison AngularChart
local notation "T" => Background.Total
local notation "V" => Background.Vec

/-- Rotated sphere-product parametrization, in the ambient vector space. -/
def rotatingPoint (L : T → V) (P : T) (b : V) (r : Space) : T :=
  act (axisField L) r.1 (param P b r.2)

theorem rotatingPoint_smooth {L : T → V} (hL : ContDiff ℝ ∞ L) (P : T) (b : V) :
    ContDiff ℝ ∞ (rotatingPoint L P b) := by
  have he : ContDiff ℝ ∞ (exp : (T →L[ℝ] T) → (T →L[ℝ] T)) :=
    contDiff_iff_contDiffAt.mpr fun y => (exp_analytic (𝕂 := ℝ) y).contDiffAt
  have hp := (param_smooth P b).comp (contDiff_snd (E := ℝ))
  exact (he.comp (contDiff_fst.smul ((generator.contDiff.comp (hL.comp hp)).const_smul (1/2:ℝ)))).clm_apply hp

def rotatingFrame (L : T → V) (P : T) (b : V) (r : Space) : E₄ →L[ℝ] T :=
  (fderiv ℝ (rotatingPoint L P b) r).comp (ContinuousLinearMap.inr ℝ ℝ E₄)

/-- Actual pullback metric in longitude/latitude coordinates, as a jointly
smooth family of bundled bilinear forms. -/
def angularRotation (L : T → V) (P : T) (b : V) (t : ℝ) : Family := fun r =>
  (Cheeger.ambientForm t (rotatingPoint L P b r)).bilinearComp (rotatingFrame L P b r) (rotatingFrame L P b r)

theorem angularRotation_smooth {L : T → V} (hL : ContDiff ℝ ∞ L) (P : T) (b : V) {t : ℝ} (ht : 0<t) :
    ContDiff ℝ ∞ (angularRotation L P b t) := by
  have hp := rotatingPoint_smooth hL P b
  have hD : ContDiff ℝ ∞ (rotatingFrame L P b) := (hp.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  apply (contDiff_clm_apply_iff (𝕜 := ℝ)).mpr; intro a
  apply (contDiff_clm_apply_iff (𝕜 := ℝ)).mpr; intro c
  exact (((contMDiff_iff_contDiff.mp (Cheeger.ambientForm_smooth ht)).comp hp).clm_apply
    (hD.clm_apply contDiff_const)).clm_apply (hD.clm_apply contDiff_const)

private theorem frame_eq {L : T → V} (hL : ContDiff ℝ ∞ L) (P : T) (b : V) (s : ℝ) (x : E₄) :
    rotatingFrame L P b (s,x) = (fderiv ℝ (act (axisField L) s) (param P b x)).comp (fderiv ℝ (param P b) x) := by
  have h : fderiv ℝ (fun z => rotatingPoint L P b (s,z)) x = rotatingFrame L P b (s,x) :=
    (((rotatingPoint_smooth hL P b).differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv
  rw [←h]
  change fderiv ℝ (act (axisField L) s ∘ param P b) x = _
  have he : ContDiff ℝ ∞ (exp : (T →L[ℝ] T) → (T →L[ℝ] T)) :=
    contDiff_iff_contDiffAt.mpr fun y => (exp_analytic (𝕂 := ℝ) y).contDiffAt
  have hs : ContDiff ℝ ∞ (act (axisField L) s) :=
    (he.comp (((generator.contDiff.comp hL).const_smul (1/2:ℝ)).const_smul s)).clm_apply contDiff_id
  exact fderiv_comp x (hs.differentiable (by simp) _) ((param_smooth P b).differentiable (by simp) _)

theorem angularRotation_apply {L : T → V} (hL : ContDiff ℝ ∞ L) (P : T) (b : V) {t : ℝ} (ht : 0<t)
    (s : ℝ) (x u v : E₄) : angularRotation L P b t (s,x) u v =
      pullback L ht (param P b x) (fderiv ℝ (param P b) x u) (fderiv ℝ (param P b) x v) s := by
  simp only [angularRotation,ContinuousLinearMap.bilinearComp_apply,Cheeger.ambientForm_apply ht,frame_eq hL]
  rfl

theorem angularRotation_param {L : T → V} (hL : ContDiff ℝ ∞ L) {P : T} {b : V} (hb : Background.Equatorial P b)
    {t : ℝ} (ht : 0<t) (s : ℝ) : slice (angularRotation L P b t) s = rotatingParam L ht (sphereParam hb) s := by
  funext x u v
  change angularRotation _ _ _ _ _ _ _ = _
  rw [angularRotation_apply hL _ _ ht]
  unfold rotatingParam
  rw [congrFun (sphere_pullback_eq hL ht _ _ _) s]
  simp only [sphereParam_differential,sphereParam_ambient]

theorem angularRotation_base {L : T → V} (hL : ContDiff ℝ ∞ L) (P : T) (b : V) {t : ℝ} (ht : 0<t) :
    slice (angularRotation L P b t) 0 = tensor (metricField P b t) := by
  funext x u v
  change angularRotation _ _ _ _ _ _ _ = metricField _ _ _ _ _ _
  have hact : act (axisField L) 0 = id := funext fun _ => by simp [act]
  rw [angularRotation_apply hL _ _ ht,metricField_apply _ _ ht]
  simp only [pullback,hact,fderiv_id,ContinuousLinearMap.id_apply,id_eq]

/-- The exact zero stationary graph and the nonnegative graph inequalities
required by the reduced curvature comparison, in the actual angular metric family. -/
theorem angularRotation_stationary {t : ℝ} (ht : 0<t) (L : T → V) (hL : ContDiff ℝ ∞ L)
    {P : T} {b : V} (hb : Background.Equatorial P b) (X Y : E₄)
    (hX : X ∈ fixed reflectCoords) (hY : Y ∈ fixed reflectCoords)
    (C : Submodule ℝ E₄) (hC : IsCompl C (fixed reflectCoords)) :
    let v := graphCurvature (angularRotation L P b t) 0 X Y (graphFirst C.subtypeL) (graphSecond C.subtypeL)
    ∃ (ψ : ℝ → C × C), ψ 0 = 0 ∧ ContDiffAt ℝ 1 ψ 0 ∧ ∀ᶠ s in 𝓝 0,
      normalDifferential v (s,ψ s) = 0 ∧ v (s,ψ s) = 0 ∧ ∀ z, 0 ≤ v (s,z) := by
  have he : graphCurvature (angularRotation L P b t) 0 X Y (graphFirst C.subtypeL) (graphSecond C.subtypeL) =
      fun r : ℝ × (C × C) => coordinateCurvature (rotatingParam L ht (sphereParam hb) r.1) 0
        (X+r.2.1.val) (Y+r.2.2.val) := by
    funext r
    rw [graphCurvature,angularRotation_param hL hb ht]
    rfl
  dsimp only
  rw [he]
  exact angular_rotation_zero_plane ht L hL hb X Y hX hY C hC

end Petersen.RotationExpansion
