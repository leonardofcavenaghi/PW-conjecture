import Petersen.SphereRotation
import Petersen.AtlasComparison
import Petersen.GaugeZeroGraph

/-! # Centering the local rotating pullback at a fixed sphere-product point -/

noncomputable section
open NormedSpace Manifold Filter Topology
open scoped ContDiff
namespace Petersen.RotationExpansion
local notation "T" => Background.Total
local notation "V" => Background.Vec
local notation "S" => 𝓘(ℝ,ℝ)

private theorem ambient_injective : Function.Injective Cheeger.ambientPoint := by
  intro p q h
  exact Prod.ext (Subtype.ext (Cheeger.coords.injective (congrArg Prod.fst h)))
    (Subtype.ext (Cheeger.coords.injective (congrArg Prod.snd h)))

/-- Joint smoothness in the deformation parameter and on the manifold. -/
theorem sphereAct_joint {L : T → V} (hL : ContDiff ℝ ∞ L) :
    ContMDiff ((𝓘(ℝ,ℝ)).prod totalModel) totalModel ∞ (fun r : ℝ × Petersen.Total => sphereAct L r.1 r.2) := by
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have he : ContDiff ℝ ∞ (exp : (T →L[ℝ] T) → (T →L[ℝ] T)) :=
    contDiff_iff_contDiffAt.mpr fun y => (exp_analytic (𝕂 := ℝ) y).contDiffAt
  have ha : ContDiff ℝ ∞ (fun q : ℝ × T => act (axisField L) q.1 q.2) :=
    (he.comp (contDiff_fst.smul (((generator.contDiff.comp hL).comp contDiff_snd).const_smul (1/2:ℝ)))).clm_apply contDiff_snd
  have h := ha.contMDiff.comp (contMDiff_fst.prodMk_space (Cheeger.ambientPoint_smooth.comp contMDiff_snd))
  have h₁ := Cheeger.coords.symm.toContinuousLinearMap.contMDiff.comp <|
    (ContinuousLinearMap.fst ℝ V V).contMDiff.comp h
  have h₂ := Cheeger.coords.symm.toContinuousLinearMap.contMDiff.comp <|
    (ContinuousLinearMap.snd ℝ V V).contMDiff.comp h
  exact (h₁.codRestrict_sphere (n := 2) fun p => (sphereAct L p.1 p.2).1.property).prodMk
    (h₂.codRestrict_sphere (n := 2) fun p => (sphereAct L p.1 p.2).2.property)

/-- After applying the inverse constant rotation at p, the pullback is
represented by a smooth family fixing p. -/
def centered (L : T → V) (p : Petersen.Total) (s : ℝ) : Petersen.Total → Petersen.Total :=
  sphereAct (fun _ => -L (Cheeger.ambientPoint p)) s ∘ sphereAct L s

theorem centered_fixed (L : T → V) (p : Petersen.Total) (s : ℝ) : centered L p s p = p := by
  apply ambient_injective
  simp only [centered,Function.comp_apply,ambient_sphereAct,act,axisField,map_neg,smul_neg]
  change (exp (- (s • ((1/2:ℝ) • generator (L (Cheeger.ambientPoint p))))) *
    exp (s • ((1/2:ℝ) • generator (L (Cheeger.ambientPoint p))))) _ = _
  rw [←exp_add_of_commute_of_mem_ball (𝕂 := ℝ) (Commute.refl _).neg_left (by simp [expSeries_radius_eq_top]) (by simp [expSeries_radius_eq_top]),neg_add_cancel,exp_zero]
  rfl

@[simp] theorem centered_zero (L : T → V) (p q : Petersen.Total) : centered L p 0 q = q := by
  apply ambient_injective
  simp [centered,ambient_sphereAct,act]

theorem centered_joint {L : T → V} (hL : ContDiff ℝ ∞ L) (p : Petersen.Total) :
    ContMDiff ((𝓘(ℝ,ℝ)).prod totalModel) totalModel ∞ (fun r : ℝ × Petersen.Total => centered L p r.1 r.2) :=
  (sphereAct_joint (L := fun _ => -L (Cheeger.ambientPoint p)) contDiff_const).comp
    (contMDiff_fst.prodMk (sphereAct_joint hL))

theorem constant_rotation_metric (w : V) (s : ℝ) (p : Petersen.Total) (X Y : E₄) {t : ℝ} (ht : 0<t) :
    (Cheeger.totalMetric ht).inner (sphereAct (fun _ => w) s p)
      (mfderiv totalModel totalModel (sphereAct (fun _ => w) s) p X)
      (mfderiv totalModel totalModel (sphereAct (fun _ => w) s) p Y) =
      (Cheeger.totalMetric ht).inner p X Y := by
  rw [congrFun (sphere_pullback_eq (L := fun _ => w) contDiff_const ht p X Y) s]
  have h : act (axisField (fun _ : T => w)) s = ⇑(exp ((s*(1/2:ℝ)) • generator w)) := by
    funext q; simp [act,axisField,smul_smul]
  simp only [pullback,h,ContinuousLinearMap.fderiv]
  rw [Cheeger.totalMetric_inner]
  exact metric_rotation w (s*(1/2)) (Cheeger.ambientPoint p) (Cheeger.ambientD p X) (Cheeger.ambientD p Y) ht

theorem centered_metric {L : T → V} (hL : ContDiff ℝ ∞ L) (p q : Petersen.Total) (s : ℝ)
    (X Y : E₄) {t : ℝ} (ht : 0<t) :
    (Cheeger.totalMetric ht).inner (centered L p s q)
      (mfderiv totalModel totalModel (centered L p s) q X)
      (mfderiv totalModel totalModel (centered L p s) q Y) =
    (Cheeger.totalMetric ht).inner (sphereAct L s q)
      (mfderiv totalModel totalModel (sphereAct L s) q X)
      (mfderiv totalModel totalModel (sphereAct L s) q Y) := by
  unfold centered
  rw [mfderiv_comp q ((sphereAct_smooth contDiff_const s).mdifferentiable (by simp) _)
    ((sphereAct_smooth hL s).mdifferentiable (by simp) q)]
  exact constant_rotation_metric _ _ _ _ _ ht

end Petersen.RotationExpansion
