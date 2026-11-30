import Petersen.LinearCoordinates
import Petersen.SphereChart
import Petersen.Sectional
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Curvature of an actual sphere metric in the normalized product chart -/

noncomputable section
open Filter Topology Set Manifold Bundle Metric
open scoped ContDiff
namespace Petersen.SphereChart

local instance : Fact (Module.finrank ℝ Cheeger.E₃ = 2+1) := ⟨by simp⟩

def productChange (x : E₄) : E₄ := (transition x.1,transition x.2)

theorem productChange_smooth : ContDiff ℝ ∞ productChange :=
  (transition_smooth.comp contDiff_fst).prodMk (transition_smooth.comp contDiff_snd)

theorem productChange_derivative : fderiv ℝ productChange 0 = ContinuousLinearMap.id ℝ E₄ := by
  have ht : HasFDerivAt (transition : E₂ → E₂) (ContinuousLinearMap.id ℝ E₂) 0 := by
    rw [← dtransition_zero]
    exact (transition_smooth.differentiable (by simp) 0).hasFDerivAt
  have hfst := ht.comp (f := @Prod.fst E₂ E₂) (0:E₄) hasFDerivAt_fst
  have hsnd := ht.comp (f := @Prod.snd E₂ E₂) (0:E₄) hasFDerivAt_snd
  exact (hfst.prodMk hsnd).fderiv


theorem inverseChart_smooth (p : Total) :
    ContMDiff 𝓘(ℝ,E₄) totalModel ∞ (extChartAt totalModel p).symm := by
  have h₁ (q : Sphere₂) : (extChartAt (𝓡 2) q).target = univ := by
    rw [extChartAt_target]
    have hq : (chartAt E₂ q).target = univ := stereographic'_target (-q)
    simp [hq]
  have h : (extChartAt totalModel p).target = univ := by
    rw [extChartAt_prod]
    rw [PartialEquiv.prod_target,h₁,h₁,univ_prod_univ]
  exact contMDiffOn_univ.mp (h ▸ contMDiffOn_extChartAt_symm (I := totalModel) p)

/-- The field of bilinear forms whose entries are `chartMetric`. -/
def chartField (g : TotalMetric) (p : Total) : FlatCoordinates.MetricField := fun x =>
  let ψ := (extChartAt totalModel p).symm
  let D : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel ψ x
  let G : E₄ →L[ℝ] E₄ →L[ℝ] ℝ := g.inner (ψ x)
  G.bilinearComp D D

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
theorem chartField_smooth (g : TotalMetric) (p : Total) : ContDiff ℝ ∞ (chartField g p) := by
  apply contDiff_clm_apply_iff.mpr
  intro X
  apply contDiff_clm_apply_iff.mpr
  intro Y
  let ψ := (extChartAt totalModel p).symm
  have hs := inverseChart_smooth p
  have hD (V : E₄) : ContMDiff 𝓘(ℝ,E₄) totalModel.tangent ∞
      (fun x => TotalSpace.mk' E₄ (E := TangentSpace totalModel) (ψ x) (mfderiv 𝓘(ℝ,E₄) totalModel ψ x V)) := by
    apply (hs.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (f := fun x : E₄ => TotalSpace.mk' E₄ (E := TangentSpace 𝓘(ℝ,E₄)) x V)
    intro x
    rw [contMDiffAt_section]
    simpa only [trivializationAt_model_space_apply] using
      (contMDiffAt_const (c := V) : ContMDiffAt 𝓘(ℝ,E₄) 𝓘(ℝ,E₄) ∞ (fun _ : E₄ => V) x)
  have hpair : ContMDiff 𝓘(ℝ,E₄) (totalModel.prod 𝓘(ℝ)) ∞
      (fun x => TotalSpace.mk' ℝ (E := Bundle.Trivial Total ℝ) (ψ x) (chartField g p x X Y)) :=
    (g.contMDiff.comp hs).clm_bundle_apply₂ (F₁ := E₄) (F₂ := E₄) (hD X) (hD Y)
  apply contMDiff_iff_contDiff.mp
  intro x
  exact (contMDiffAt_totalSpace.mp (hpair x)).2

/-- Model coordinates for the normalized parametrization in Appendix A, with
the orthonormal axes chosen by the canonical chart at the center. -/
def radialParam (p : Total) (x : E₄) : Total := (extChartAt totalModel p).symm (productChange x)

/-- The orthonormal coordinates of the tangent plane chosen by mathlib's atlas. -/
def orthCoords (p : Sphere₂) : Orth (-p) ≃ₗᵢ[ℝ] E₂ :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere (-p))).repr

private theorem sphereParam_eq (p : Sphere₂) (x : E₂) :
    (stereographic' 2 (-p)).symm (transition x) = normalized (-p) ((orthCoords p).symm x) := by
  let v := (orthCoords p).symm x
  have ht : orthCoords p (transition v) = transition x := by simp [transition,scale,v]
  have h := (chartAt_normalized p v).trans ht
  change (stereographic' 2 (-p)) (normalized (-p) v) = transition x at h
  rw [← h]
  apply (stereographic' 2 (-p)).left_inv
  rw [stereographic'_source]
  intro heq
  have he : normalized (-p) v = -p := heq
  have ho : inner ℝ (-p).val v.val = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hinner := congrArg (fun y : Sphere₂ => inner ℝ (-p).val y.val) he
  change inner ℝ (-p).val ((√(1+‖v‖^2))⁻¹ • (-(-p).val+v.val)) = inner ℝ (-p).val (-p).val at hinner
  have hp : inner ℝ (-p).val (-p).val = 1 := by simp
  rw [real_inner_smul_right,inner_add_right,inner_neg_right,ho,hp] at hinner
  have hn : 0 < (√(1+‖v‖^2))⁻¹ := by positivity
  linarith

/-- Both factors of the metric parametrization are the normalized sphere
charts used to compute the radial jets. -/
theorem radialParam_eq (p : Total) (x : E₄) :
    radialParam p x = (normalized (-p.1) ((orthCoords p.1).symm x.1),
      normalized (-p.2) ((orthCoords p.2).symm x.2)) :=
  Prod.ext (sphereParam_eq p.1 x.1) (sphereParam_eq p.2 x.2)

def radialMetric (g : TotalMetric) (p : Total) : ChartTensor := fun x X Y =>
  let D := mfderiv 𝓘(ℝ,E₄) totalModel (radialParam p) x
  g.inner (radialParam p x) (D X) (D Y)

theorem radialMetric_eq (g : TotalMetric) (p : Total) :
    radialMetric g p = ChartCurvature.pull productChange (chartField g p) := by
  funext x X Y
  have h := mfderiv_comp x ((inverseChart_smooth p).mdifferentiable (by simp) _)
    (productChange_smooth.contMDiff.mdifferentiable (by simp) x)
  change g.inner _ (mfderiv 𝓘(ℝ,E₄) totalModel ((extChartAt totalModel p).symm ∘ productChange) x X)
    (mfderiv 𝓘(ℝ,E₄) totalModel ((extChartAt totalModel p).symm ∘ productChange) x Y) = _
  rw [h,mfderiv_eq_fderiv]
  rfl

theorem center_eq_zero (p : Total) : extChartAt totalModel p p = 0 := by
  have h (u : Sphere₂) : stereographic' 2 (-u) u = 0 := by
    change (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere (-u))).repr
      (stereographic (norm_eq_of_mem_sphere (-u)) u) = _
    rw [stereographic_neg_apply, map_zero]
  exact Prod.ext (h p.1) (h p.2)

/-- At every base point, the curvature numerator in the radial coordinates
agrees with the numerator in the theorem statement for every pair of vectors. -/
theorem radial_curvature_eq (g : TotalMetric) (p : Total) (X Y : E₄) :
    coordinateCurvature (radialMetric g p) 0 X Y = curvatureNumerator g p X Y := by
  unfold curvatureNumerator
  rw [center_eq_zero,radialMetric_eq]
  apply ChartCurvature.curvature_pull productChange_smooth (chartField_smooth g p)
    (by simp [productChange,transition]) productChange_derivative
    (d2_odd_zero productChange_smooth (by ext v <;> simp [productChange,transition,scale]))
  intro a b
  exact g.symm _ _ _

/-- Radial metric as a smooth bilinear field, so that the chart axes can
be replaced by any other basis before computing the curvature. -/
def radialField (g : TotalMetric) (p : Total) : FlatCoordinates.MetricField := fun x =>
  let D := fderiv ℝ productChange x
  (chartField g p (productChange x)).bilinearComp D D

theorem radialField_smooth (g : TotalMetric) (p : Total) : ContDiff ℝ ∞ (radialField g p) := by
  apply contDiff_clm_apply_iff.mpr
  intro X
  apply contDiff_clm_apply_iff.mpr
  intro Y
  have hd (V : E₄) : ContDiff ℝ ∞ (fun x => fderiv ℝ productChange x V) :=
    (productChange_smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (((chartField_smooth g p).comp productChange_smooth).clm_apply (hd X)).clm_apply (hd Y)

/-- Evaluation in radial coordinates in any linear frame gives the
geometric numerator used in the existence statement. -/
theorem radial_curvature_in_frame (g : TotalMetric) (p : Total) (L : E₄ ≃L[ℝ] E₄) (X Y : E₄) :
    coordinateCurvature (ChartCurvature.pull L (radialField g p)) 0 X Y =
      curvatureNumerator g p (L X) (L Y) := by
  rw [LinearCoordinates.curvature_pull_zero L ((radialField_smooth g p).differentiable (by simp) 0)]
  have he : FlatCoordinates.tensor (radialField g p) = radialMetric g p := (radialMetric_eq g p).symm
  rw [he,radial_curvature_eq]

end Petersen.SphereChart
