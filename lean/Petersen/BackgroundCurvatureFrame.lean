import Petersen.BackgroundCurvatureComponents
import Petersen.SmoothBackground
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The concrete equatorial axes in the intrinsic normalized sphere charts -/

noncomputable section
namespace Petersen.BackgroundCurvature
open Manifold Metric Matrix Real SphereChart
open scoped Matrix EuclideanSpace ContDiff RealInnerProductSpace

/-- Point at longitude with cosine c and sine s, on the sphere's equator. -/
def spherePoint (c s : ℝ) (h : c^2+s^2=1) : Sphere₂ :=
  ⟨!₂[c,s,0],by
    rw [mem_sphere_zero_iff_norm]
    have hs : ‖(!₂[c,s,0] : Cheeger.E₃)‖^2 = 1 := by
      simpa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ] using h
    nlinarith [norm_nonneg (!₂[c,s,0] : Cheeger.E₃)]⟩

private def tangentAxes (c s : ℝ) (v : E₂) : Cheeger.E₃ := !₂[-s*v 0,c*v 0,v 1]

private theorem axes_mem {c s : ℝ} (h : c^2+s^2=1) (v : E₂) :
    tangentAxes c s v ∈ SphereChart.Orth (-(spherePoint c s h)) := by
  rw [SphereChart.Orth,Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [EuclideanSpace.inner_eq_star_dotProduct,spherePoint,tangentAxes]
  ring

/-- The angular and vertical coordinate vectors give an orthonormal frame of
the tangent plane. The formula is regular also at s=0. -/
def sphereFrame {c s : ℝ} (h : c^2+s^2=1) :
    E₂ ≃ₗᵢ[ℝ] SphereChart.Orth (-(spherePoint c s h)) where
  toFun v := ⟨tangentAxes c s v,axes_mem h v⟩
  invFun v := !₂[-s*v.val 0+c*v.val 1,v.val 2]
  left_inv v := by ext i; fin_cases i <;> simp [tangentAxes]; grind only
  right_inv v := by
    have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
    simp [spherePoint,EuclideanSpace.inner_eq_star_dotProduct] at hv
    change -(v.val 1*s) + -(v.val 0*c) = 0 at hv
    apply Subtype.ext
    ext i; fin_cases i <;> simp [tangentAxes]
    · linear_combination (v.val 0)*h + c*hv
    · linear_combination (v.val 1)*h + s*hv
  map_add' v w := by apply Subtype.ext; ext i; fin_cases i <;> simp [tangentAxes] <;> ring
  map_smul' r v := by apply Subtype.ext; ext i; fin_cases i <;> simp [tangentAxes] <;> ring
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖tangentAxes c s v‖^2=‖v‖^2
    simp [tangentAxes,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
    linear_combination (v 0)^2*h

def center {c s : ℝ} (h : c^2+s^2=1) : Total :=
  (spherePoint 1 0 (by norm_num),spherePoint c s h)

def sphereChange {c s : ℝ} (h : c^2+s^2=1) : E₂ ≃L[ℝ] E₂ :=
  ((sphereFrame h).trans (orthCoords (spherePoint c s h))).toContinuousLinearEquiv

def chartChange {c s : ℝ} (h : c^2+s^2=1) : E₄ ≃L[ℝ] E₄ :=
  (sphereChange (show (1:ℝ)^2+0^2=1 by norm_num)).prodCongr (sphereChange h)

private def rawSphere (c s : ℝ) (v : E₂) : Background.Vec := fun i =>
  Certificate.chartComponent (![c,s,0] i) (![-s,c,0] i) (![0,0,1] i) (v 0) (v 1)

private theorem normalized_ambient {c s : ℝ} (h : c^2+s^2=1) (v : E₂) :
    Cheeger.point (normalized (-(spherePoint c s h)) (sphereFrame h v)) = rawSphere c s v := by
  ext i
  change ((√(1+‖sphereFrame h v‖^2))⁻¹ •
    (-(-(spherePoint c s h)).val + (sphereFrame h v).val) : Cheeger.E₃) i = _
  rw [(sphereFrame h).norm_map]
  change ((√(1+‖v‖^2))⁻¹ • (-(-(spherePoint c s h)).val + tangentAxes c s v)) i = _
  fin_cases i <;> simp [rawSphere,Certificate.chartComponent,EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succ,spherePoint,tangentAxes] <;> ring_nf

def param {c s : ℝ} (h : c^2+s^2=1) (x : E₄) : Total := radialParam (center h) (chartChange h x)

theorem param_smooth {c s : ℝ} (h : c^2+s^2=1) :
    ContMDiff 𝓘(ℝ,E₄) totalModel ∞ (param h) :=
  ((inverseChart_smooth _).comp productChange_smooth.contMDiff).comp (chartChange h).toContinuousLinearMap.contMDiff

theorem param_ambient {c s : ℝ} (h : c^2+s^2=1) (x : E₄) :
    Cheeger.ambientPoint (param h x) = (rawSphere 1 0 x.1,rawSphere c s x.2) := by
  rw [param,radialParam_eq]
  have H {a b : ℝ} (hab : a^2+b^2=1) (v : E₂) : Cheeger.point (normalized (-(spherePoint a b hab))
      ((orthCoords _).symm (sphereChange hab v))) = rawSphere a b v := by
    rw [show (orthCoords (spherePoint a b hab)).symm (sphereChange hab v) = sphereFrame hab v from
      (orthCoords _).symm_apply_apply _]
    exact normalized_ambient hab v
  exact Prod.ext (H _ x.1) (H h x.2)

theorem vector_eq (x : Coords) : vector x = (!₂[x 0,x 1],!₂[x 2,x 3]) := by
  have h0 : idx.symm 0 = Sum.inl 0 := rfl
  have h1 : idx.symm 1 = Sum.inl 1 := rfl
  have h2 : idx.symm 2 = Sum.inr 0 := rfl
  have h3 : idx.symm 3 = Sum.inr 1 := rfl
  ext i <;> fin_cases i <;> simp [vector,axis,Fin.sum_univ_succ,h0,h1,h2,h3,coordBasis,EuclideanSpace.basisFun_apply]

open Certificate Certificate.BackgroundJets

private theorem chart_shift (p a b u v : ℝ) : HasDerivAt
    (fun r : ℝ => chartComponent p a b (u+r) v) (deriv (fun y => chartComponent p a b y v) u) 0 := by
  let F := fun x => chartComponent p a b x v
  have h : HasDerivAt F (deriv F (u+0)) (u+0) := (chart_derivative p a b _ v).differentiableAt.hasDerivAt
  simpa [Function.comp_def,F] using h.comp (h := fun r => u+r) 0 ((hasDerivAt_id' (0:ℝ)).const_add u)

private theorem raw_du (c s u v t : ℝ) :
    HasDerivAt (fun r : ℝ => rawSphere c s !₂[t*u+r,t*v]) (sample c s u v t).dU 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  exact chart_shift _ _ _ _ _

private theorem raw_dv (c s u v t : ℝ) :
    HasDerivAt (fun r : ℝ => rawSphere c s !₂[t*u,t*v+r]) (sample c s u v t).dV 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  change HasDerivAt (fun r => chartComponent _ _ _ (t*u) (t*v+r))
    (deriv (fun z => chartComponent _ _ _ z (t*u)) (t*v)) 0
  have he (z : ℝ) (p a b : ℝ) : chartComponent p a b (t*u) z = chartComponent p b a z (t*u) := by
    simp [chartComponent,add_right_comm]
  simp_rw [he]
  exact chart_shift _ _ _ _ _

private theorem coords_add_axis (d : Coords) (i : Fin 4) (t r : ℝ) :
    t • vector d + r • axis i = (!₂[t*d 0+r*basisDir i 0,t*d 1+r*basisDir i 1],
      !₂[t*d 2+r*basisDir i 2,t*d 3+r*basisDir i 3]) := by
  rw [← vector_basis i,vector_eq,vector_eq]
  ext k <;> fin_cases k <;> rfl

private theorem param_column_curve {c s : ℝ} (h : c^2+s^2=1) (d : Coords) (i : Index) (t : ℝ) :
    let A := sample 1 0 (d 0) (d 1) t
    let B := sample c s (d 2) (d 3) t
    HasDerivAt (fun r : ℝ => Cheeger.ambientPoint (param h (t • vector d+r • axis i)))
      (coordinateColumns A B i) 0 := by
  dsimp only
  simp_rw [param_ambient,coords_add_axis]
  fin_cases i
  · simpa [coordinateColumns,basisDir] using (raw_du 1 0 (d 0) (d 1) t).prodMk
      (hasDerivAt_const 0 (rawSphere c s !₂[t*d 2,t*d 3]))
  · simpa [coordinateColumns,basisDir] using (raw_dv 1 0 (d 0) (d 1) t).prodMk
      (hasDerivAt_const 0 (rawSphere c s !₂[t*d 2,t*d 3]))
  · simpa [coordinateColumns,basisDir] using (hasDerivAt_const 0 (rawSphere 1 0 !₂[t*d 0,t*d 1])).prodMk
      (raw_du c s (d 2) (d 3) t)
  · simpa [coordinateColumns,basisDir] using (hasDerivAt_const 0 (rawSphere 1 0 !₂[t*d 0,t*d 1])).prodMk
      (raw_dv c s (d 2) (d 3) t)

theorem param_column {c s : ℝ} (h : c^2+s^2=1) (d : Coords) (i : Index) (t : ℝ) :
    let A := sample 1 0 (d 0) (d 1) t
    let B := sample c s (d 2) (d 3) t
    let z := t • vector d
    Cheeger.ambientD (param h z) (mfderiv 𝓘(ℝ,E₄) totalModel (param h) z (axis i)) =
      coordinateColumns A B i := by
  let z := t • vector d
  let F := Cheeger.ambientPoint ∘ param h
  have hF : ContDiff ℝ ∞ F := contMDiff_iff_contDiff.mp (Cheeger.ambientPoint_smooth.comp (param_smooth h))
  have hd : HasDerivAt (fun r : ℝ => z+r • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add z
  have hfd := (hF.differentiable (by simp) (z+0 • axis i)).hasFDerivAt.comp_hasDerivAt 0 hd
  have hv := hfd.unique (param_column_curve h d i t)
  simp only [zero_smul,add_zero] at hv
  have he := mfderiv_comp z (Cheeger.ambientPoint_smooth.mdifferentiable (by simp) _)
    ((param_smooth h).mdifferentiable (by simp) _)
  rw [mfderiv_eq_fderiv] at he
  rw [Cheeger.ambientD_eq] at he
  exact (congrArg (fun L : E₄ →L[ℝ] Background.Total => L (axis i)) he).symm.trans hv

def field (g : TotalMetric) {c s : ℝ} (h : c^2+s^2=1) (x : E₄) : Bil :=
  let L := (chartChange h).toContinuousLinearMap
  (radialField g (center h) (L x)).bilinearComp L L

theorem field_pull (g : TotalMetric) {c s : ℝ} (h : c^2+s^2=1) :
    FlatCoordinates.tensor (field g h) = ChartCurvature.pull (chartChange h) (radialField g (center h)) := by
  funext x a b
  simp [FlatCoordinates.tensor,field,ChartCurvature.pull,(chartChange h).fderiv]

set_option maxHeartbeats 1000000 in
theorem field_smooth (g : TotalMetric) {c s : ℝ} (h : c^2+s^2=1) :
    ContDiff ℝ ∞ (field g h) := by
  apply contDiff_clm_apply_iff.mpr
  intro a
  apply contDiff_clm_apply_iff.mpr
  intro b
  change ContDiff ℝ ∞ (fun z => radialField g (center h) (chartChange h z) (chartChange h a) (chartChange h b))
  exact (((radialField_smooth g (center h)).comp (chartChange h).contDiff).clm_apply
    (contDiff_const (c := chartChange h a))).clm_apply (contDiff_const (c := chartChange h b))

/-- The normalized metric in arbitrary fixed chart axes is the pullback of
the actual tangent metric by the parametrization in those axes. -/
theorem pull_radial_apply (g : TotalMetric) (p : Total) (L : E₄ ≃L[ℝ] E₄) (x a b : E₄) :
    ChartCurvature.pull L (radialField g p) x a b =
      let F := radialParam p ∘ L
      g.inner (F x) (mfderiv 𝓘(ℝ,E₄) totalModel F x a) (mfderiv 𝓘(ℝ,E₄) totalModel F x b) := by
  have hs : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ (radialParam p) :=
    (inverseChart_smooth _).comp productChange_smooth.contMDiff
  have hL : ContMDiff 𝓘(ℝ,E₄) 𝓘(ℝ,E₄) ∞ L := L.toContinuousLinearMap.contMDiff
  have hd := mfderiv_comp x (hs.mdifferentiable (by simp) (L x)) (hL.mdifferentiable (by simp) x)
  rw [mfderiv_eq_fderiv,L.fderiv] at hd
  have hr : FlatCoordinates.tensor (radialField g p) = radialMetric g p := (radialMetric_eq g p).symm
  dsimp only [ChartCurvature.pull]
  rw [L.fderiv,hd]
  exact congrFun (congrFun (congrFun hr (L x)) (L a)) (L b)

theorem field_actual (g : TotalMetric) {c s : ℝ} (h : c^2+s^2=1) (x a b : E₄) :
    field g h x a b = g.inner (param h x)
      (mfderiv 𝓘(ℝ,E₄) totalModel (param h) x a) (mfderiv 𝓘(ℝ,E₄) totalModel (param h) x b) := by
  have hv := congrFun (congrFun (congrFun (field_pull g h) x) a) b
  exact hv.trans (pull_radial_apply g (center h) (chartChange h) x a b)

/-- At each standard base point and for every pair of vectors, the intrinsic
background curvature numerator is exactly the independently checked six-by-six
Riemann contraction in the manuscript's angular and vertical coordinates. -/
theorem intrinsic_eq_chartNumerator {c s : ℝ} (h : c^2+s^2=1) (x y : Coords) :
    curvatureNumerator (Cheeger.totalMetric (t:=1) (by norm_num)) (center h)
      (chartChange h (vector x)) (chartChange h (vector y)) = CheegerCurvature.chartNumerator c s x y := by
  let g := Cheeger.totalMetric (t:=1) (by norm_num)
  rw [← radial_curvature_in_frame g,← field_pull]
  apply curvature_of_metric_rays h (field_smooth g h) _ _ x y
  · intro z a b
    rw [field_actual,field_actual,g.symm]
  · intro d i j t
    rw [field_actual,realMetricRay_eq_metric h]
    rw [show g = Cheeger.totalMetric (t:=1) (by norm_num) from rfl,Cheeger.totalMetric_inner]
    unfold Cheeger.totalPair
    rw [param_column,param_column,param_ambient,vector_eq]
    rfl

end Petersen.BackgroundCurvature
