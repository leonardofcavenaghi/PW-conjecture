import Petersen.BackgroundCurvatureFrame
import Petersen.DiagonalRotation
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Orthogonal transport of the background curvature to all sphere pairs -/

noncomputable section
namespace Petersen.BackgroundCurvature
open Manifold Metric Matrix Real SphereChart
open scoped Matrix EuclideanSpace ContDiff RealInnerProductSpace
abbrev Orthogonal := Cheeger.E₃ ≃ₗᵢ[ℝ] Cheeger.E₃

def sphereMap (R : Orthogonal) (p : Sphere₂) : Sphere₂ :=
  ⟨R p.val, by rw [mem_sphere_zero_iff_norm,R.norm_map]; simp⟩

def totalMap (R : Orthogonal) (p : Total) : Total := (sphereMap R p.1,sphereMap R p.2)

/-- Two reflections align the first point and then the second, leaving the
already aligned first point fixed. This includes the parallel pairs. -/
theorem standard_center_orbit (p : Total) :
    ∃ (c s : ℝ) (h : c^2+s^2=1) (R : Orthogonal), totalMap R (center h) = p := by
  let c := inner ℝ p.1.val p.2.val
  have hc : |c| ≤ 1 := by simpa [c] using abs_real_inner_le_norm p.1.val p.2.val
  let s := √(1-c^2)
  have h₀ : 0 ≤ 1-c^2 := by
    have := abs_le.mp hc
    nlinarith [mul_nonneg (show 0 ≤ 1+c by linarith [this.1]) (show 0 ≤ 1-c by linarith [this.2])]
  have h : c^2+s^2=1 := by rw [show s^2 = 1-c^2 from Real.sq_sqrt h₀]; ring
  let u := (center h).1.val
  let v := (center h).2.val
  let R₁ : Orthogonal := (ℝ ∙ (u-p.1.val))ᗮ.reflection
  have h₁ : R₁ u = p.1.val := Submodule.reflection_sub (by simp [u])
  let R₂ : Orthogonal := (ℝ ∙ (R₁ v-p.2.val))ᗮ.reflection
  have h₂ : R₂ (R₁ v) = p.2.val := Submodule.reflection_sub (by simp [v])
  have hinner : inner ℝ v u = c := by
    simp [v,u,center,spherePoint,EuclideanSpace.inner_eq_star_dotProduct]
  have hfix : R₂ p.1.val = p.1.val := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_left,← h₁,R₁.inner_map_map,
      h₁,hinner,real_inner_comm p.1.val p.2.val]
    exact sub_self _
  refine ⟨c,s,h,R₁.trans R₂,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change R₂ (R₁ u) = p.1.val; rw [h₁,hfix]
  · exact h₂

/-- Ambient rotation in Cartesian coordinates. -/
def ambientMap (R : Orthogonal) : Background.Vec ≃L[ℝ] Background.Vec :=
  Cheeger.coords.symm.trans (R.toContinuousLinearEquiv.trans Cheeger.coords)

theorem ambientMap_dot (R : Orthogonal) (x y : Background.Vec) :
    ambientMap R x ⬝ᵥ ambientMap R y = x ⬝ᵥ y := by
  simpa only [Cheeger.inner_coords,ContinuousLinearEquiv.apply_symm_apply] using R.inner_map_map
    (Cheeger.coords.symm x) (Cheeger.coords.symm y)

def ambientTotal (R : Orthogonal) : Background.Total →L[ℝ] Background.Total :=
  (ambientMap R).toContinuousLinearMap.prodMap (ambientMap R).toContinuousLinearMap

theorem metric_orthogonal (R : Orthogonal) {t : ℝ} (ht : 0<t) (p x y : Background.Total) :
    Background.metric (ambientTotal R p) ht (ambientTotal R x) (ambientTotal R y) =
      Background.metric p ht x y := RotationExpansion.metric_diagonal _ (ambientMap_dot R) p x y ht

private def orthMap (R : Orthogonal) (p : Sphere₂) :
    Orth (-p) ≃ₗᵢ[ℝ] Orth (-(sphereMap R p)) where
  toFun v := ⟨R v.val,by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change inner ℝ (-R p.val) (R v.val) = 0
    rw [← (show R (-p.val) = -(R p.val) from map_neg R p.val),R.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property⟩
  invFun v := ⟨R.symm v.val,by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change inner ℝ (-p.val) (R.symm v.val) = 0
    rw [← R.inner_map_map, R.apply_symm_apply,show R (-p.val) = -(R p.val) from map_neg R p.val]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property⟩
  left_inv v := Subtype.ext (R.symm_apply_apply _)
  right_inv v := Subtype.ext (R.apply_symm_apply _)
  map_add' u v := Subtype.ext (R.map_add _ _)
  map_smul' r v := Subtype.ext (R.map_smul _ _)
  norm_map' v := R.norm_map _

private def orthChange (R : Orthogonal) (p : Sphere₂) : E₂ ≃ₗᵢ[ℝ] E₂ :=
  (orthCoords p).symm.trans ((orthMap R p).trans (orthCoords (sphereMap R p)))

def tangentChange (R : Orthogonal) (p : Total) : E₄ ≃L[ℝ] E₄ :=
  (orthChange R p.1).toContinuousLinearEquiv.prodCongr (orthChange R p.2).toContinuousLinearEquiv

private theorem norm_map_eq (R : Orthogonal) (p : Sphere₂) (x : E₂) :
    normalized (-(sphereMap R p)) ((orthCoords _).symm (orthChange R p x)) =
      sphereMap R (normalized (-p) ((orthCoords p).symm x)) := by
  have he : (orthCoords (sphereMap R p)).symm (orthChange R p x) =
      orthMap R p ((orthCoords p).symm x) := (orthCoords _).symm_apply_apply _
  rw [he]
  apply Subtype.ext
  change (√(1+‖orthMap R p _‖^2))⁻¹ • (-(-R p.val) + R _) =
    R ((√(1+‖(orthCoords p).symm x‖^2))⁻¹ • (-(-p.val)+_))
  rw [(orthMap R p).norm_map,R.map_smul,R.map_add,neg_neg,neg_neg]

theorem radial_map (R : Orthogonal) (p : Total) (x : E₄) :
    radialParam (totalMap R p) (tangentChange R p x) = totalMap R (radialParam p x) := by
  rw [radialParam_eq,radialParam_eq]
  exact Prod.ext (norm_map_eq R p.1 x.1) (norm_map_eq R p.2 x.2)

theorem ambient_totalMap (R : Orthogonal) (p : Total) :
    Cheeger.ambientPoint (totalMap R p) = ambientTotal R (Cheeger.ambientPoint p) := by
  change _ = (Cheeger.coords (R (Cheeger.coords.symm (Cheeger.coords p.1.val))),
    Cheeger.coords (R (Cheeger.coords.symm (Cheeger.coords p.2.val))))
  simp only [ContinuousLinearEquiv.symm_apply_apply]; rfl

private def localAmbient (p : Total) (L : E₄ ≃L[ℝ] E₄) : E₄ → Background.Total :=
  Cheeger.ambientPoint ∘ (radialParam p ∘ L)

private theorem localParam_smooth (p : Total) (L : E₄ ≃L[ℝ] E₄) :
    ContMDiff 𝓘(ℝ,E₄) totalModel ∞ (radialParam p ∘ L) :=
  ((inverseChart_smooth _).comp productChange_smooth.contMDiff).comp L.toContinuousLinearMap.contMDiff

private theorem localAmbient_smooth (p : Total) (L : E₄ ≃L[ℝ] E₄) :
    ContDiff ℝ ∞ (localAmbient p L) :=
  contMDiff_iff_contDiff.mp (Cheeger.ambientPoint_smooth.comp (localParam_smooth p L))

private theorem localAmbient_d (p : Total) (L : E₄ ≃L[ℝ] E₄) (x v : E₄) :
    fderiv ℝ (localAmbient p L) x v = Cheeger.ambientD (radialParam p (L x))
      (mfderiv 𝓘(ℝ,E₄) totalModel (radialParam p ∘ L) x v) := by
  have he := mfderiv_comp x (Cheeger.ambientPoint_smooth.mdifferentiable (by simp) _)
    ((localParam_smooth p L).mdifferentiable (by simp) x)
  rw [mfderiv_eq_fderiv,Cheeger.ambientD_eq] at he
  exact congrArg (fun f : E₄ →L[ℝ] Background.Total => f v) he

private theorem pull_localAmbient {t : ℝ} (ht : 0<t) (p : Total) (L : E₄ ≃L[ℝ] E₄) (x a b : E₄) :
    ChartCurvature.pull L (radialField (Cheeger.totalMetric ht) p) x a b =
      Background.metric (localAmbient p L x) ht
        (fderiv ℝ (localAmbient p L) x a) (fderiv ℝ (localAmbient p L) x b) := by
  rw [pull_radial_apply,Cheeger.totalMetric_inner,localAmbient_d,localAmbient_d]
  rfl

private theorem localAmbient_map (R : Orthogonal) (p : Total) :
    localAmbient (totalMap R p) (tangentChange R p) =
      ambientTotal R ∘ localAmbient p (ContinuousLinearEquiv.refl ℝ E₄) := by
  funext x
  exact (congrArg Cheeger.ambientPoint (radial_map R p x)).trans (ambient_totalMap R _)

private theorem pull_orthogonal {t : ℝ} (ht : 0<t) (R : Orthogonal) (p : Total) :
    ChartCurvature.pull (tangentChange R p) (radialField (Cheeger.totalMetric ht) (totalMap R p)) =
      ChartCurvature.pull (ContinuousLinearEquiv.refl ℝ E₄) (radialField (Cheeger.totalMetric ht) p) := by
  funext x a b
  let L := ContinuousLinearEquiv.refl ℝ E₄
  have he := fderiv_comp x ((ambientTotal R).differentiableAt (x := localAmbient p L x))
    ((localAmbient_smooth p L).differentiable (by simp) x)
  rw [(ambientTotal R).fderiv] at he
  rw [pull_localAmbient,pull_localAmbient,localAmbient_map,he]
  exact metric_orthogonal R ht _ _ _

/-- Intrinsic curvature numerators of the Cheeger metric are invariant under
every simultaneous orthogonal transformation of the two sphere factors. -/
theorem intrinsic_orthogonal {t : ℝ} (ht : 0<t) (R : Orthogonal) (p : Total) (X Y : E₄) :
    curvatureNumerator (Cheeger.totalMetric ht) (totalMap R p) (tangentChange R p X) (tangentChange R p Y) =
      curvatureNumerator (Cheeger.totalMetric ht) p X Y := by
  rw [← radial_curvature_in_frame (Cheeger.totalMetric ht),pull_orthogonal]
  exact radial_curvature_in_frame _ p (ContinuousLinearEquiv.refl ℝ E₄) X Y

set_option linter.unusedVariables false in
theorem intrinsic_standard_orbit (p : Total) : ∃ (c s : ℝ) (h : c^2+s^2=1) (L : E₄ ≃L[ℝ] E₄),
    ∀ x y, curvatureNumerator (Cheeger.totalMetric (t:=1) (by norm_num)) p (L (vector x)) (L (vector y)) =
      Certificate.CheegerCurvature.chartNumerator c s x y := by
  obtain ⟨c,s,h,R,he⟩ := standard_center_orbit p
  refine ⟨c,s,h,(chartChange h).trans (tangentChange R (center h)),?_⟩
  intro x y
  rw [← he]
  exact (intrinsic_orthogonal _ R _ _ _).trans (intrinsic_eq_chartNumerator h x y)

theorem radialParam_zero (p : Total) : radialParam p 0 = p := by
  have hp : productChange 0 = 0 := by simp [productChange,transition]
  rw [radialParam,hp,← center_eq_zero p]
  exact extChartAt_to_inv (I := totalModel) p

set_option maxHeartbeats 2000000 in
theorem radialParam_framed_derivative (p : Total) (L : E₄ ≃L[ℝ] E₄) :
    mfderiv 𝓘(ℝ,E₄) totalModel (radialParam p ∘ L) 0 = L.toContinuousLinearMap := by
  have hp : productChange 0 = 0 := by simp [productChange,transition]
  have hr : Set.range totalModel = Set.univ := by rw [ModelWithCorners.range_prod]; simp
  have hi := mfderivWithin_range_extChartAt_symm (I := totalModel) (x := p)
  rw [hr,mfderivWithin_univ,center_eq_zero] at hi
  have hd := mfderiv_comp (0:E₄) ((inverseChart_smooth p).mdifferentiable (by simp) _)
    (productChange_smooth.contMDiff.mdifferentiable (by simp) 0)
  rw [hp,hi,mfderiv_eq_fderiv,productChange_derivative] at hd
  have hs : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ (radialParam p) :=
    (inverseChart_smooth p).comp productChange_smooth.contMDiff
  have hL : ContMDiff 𝓘(ℝ,E₄) 𝓘(ℝ,E₄) ∞ L := L.toContinuousLinearMap.contMDiff
  have he := mfderiv_comp (0:E₄) (hs.mdifferentiable (by simp) (L 0)) (hL.mdifferentiable (by simp) (0:E₄))
  change mfderiv 𝓘(ℝ,E₄) totalModel (radialParam p) 0 = _ at hd
  rw [L.map_zero,hd,mfderiv_eq_fderiv,L.fderiv] at he
  exact he

private theorem localAmbient_zero (p : Total) (L : E₄ ≃L[ℝ] E₄) (v : E₄) :
    fderiv ℝ (localAmbient p L) 0 v = Cheeger.ambientD p (L v) := by
  rw [localAmbient_d,radialParam_framed_derivative,map_zero,radialParam_zero]
  rfl

/-- The coordinate isometry for the simultaneous transformation sends the
ambient realization of each true tangent vector to its orthogonal image. -/
theorem ambientD_orthogonal (R : Orthogonal) (p : Total) (v : E₄) :
    Cheeger.ambientD (totalMap R p) (tangentChange R p v) =
      ambientTotal R (Cheeger.ambientD p v) := by
  let L := ContinuousLinearEquiv.refl ℝ E₄
  have he := fderiv_comp (0:E₄) ((ambientTotal R).differentiableAt (x := localAmbient p L 0))
    ((localAmbient_smooth p L).differentiable (by simp) 0)
  rw [(ambientTotal R).fderiv] at he
  rw [← localAmbient_zero,localAmbient_map,he]
  exact congrArg (ambientTotal R) (localAmbient_zero p L v)

end Petersen.BackgroundCurvature
