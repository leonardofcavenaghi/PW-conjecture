import Petersen.ChartCurvature
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Curvature under invertible linear coordinate changes

The Christoffel covectors and the metric transform in the fixed project basis.
The two basis changes cancel against the inverse metric in each contraction.
-/

noncomputable section
open Matrix
open scoped Matrix ContDiff
namespace Petersen.LinearCoordinates
open FlatCoordinates

/-- The inverse metric pairs a pair of covectors independently of an
invertible simultaneous change of coordinates in their components. -/
theorem inverse_contraction {ι : Type*} [Fintype ι] [DecidableEq ι] (P M : Matrix ι ι ℝ)
    (hP : IsUnit P.det) (v w : ι → ℝ) :
    (Pᵀ *ᵥ v) ⬝ᵥ (Pᵀ*M*P)⁻¹ *ᵥ (Pᵀ *ᵥ w) = v ⬝ᵥ M⁻¹ *ᵥ w := by
  have hPt : IsUnit Pᵀ.det := by simpa using hP
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hPt,Matrix.mul_one,Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv_cancel_left _ _ hP]

def basisChange (L : E₄ ≃L[ℝ] E₄) : Matrix FrameIndex FrameIndex ℝ :=
  LinearMap.toMatrix coordBasis coordBasis L.toLinearEquiv.toLinearMap

def components (v : E₄ →ₗ[ℝ] ℝ) (i : FrameIndex) : ℝ := v (coordBasis i)

theorem components_comp (L : E₄ ≃L[ℝ] E₄) (v : E₄ →ₗ[ℝ] ℝ) :
    (fun i => v (L (coordBasis i))) = (basisChange L)ᵀ *ᵥ components v := by
  funext i
  have h := congrArg v (coordBasis.sum_repr (L (coordBasis i)))
  simpa only [map_sum,map_smul,smul_eq_mul,basisChange,components,mulVec, dotProduct,
    transpose_apply,LinearMap.toMatrix_apply] using h.symm

theorem matrix_pull (L : E₄ ≃L[ℝ] E₄) (G : MetricField) (x : E₄) :
    metricMatrix (ChartCurvature.pull L G) x = (basisChange L)ᵀ * metricMatrix (tensor G) (L x) * basisChange L := by
  have h := LinearMap.BilinForm.toMatrix_comp coordBasis coordBasis (G (L x)).toBilinForm
    L.toLinearEquiv.toLinearMap L.toLinearEquiv.toLinearMap
  have hM : metricMatrix (tensor G) (L x) = LinearMap.BilinForm.toMatrix coordBasis (G (L x)).toBilinForm := by
    ext i j
    simp [metricMatrix,tensor,LinearMap.BilinForm.toMatrix_apply]
  rw [hM,basisChange,← h]
  ext i j
  simp [ChartCurvature.pull, metricMatrix, LinearMap.BilinForm.toMatrix_apply, L.fderiv]

private theorem dir_comp (L : E₄ ≃L[ℝ] E₄) (f : E₄ → ℝ) (a : E₄) :
    direction a (fun x => f (L x)) = fun x => direction (L a) f (L x) := by
  funext x
  exact congrArg (fun d : E₄ →L[ℝ] ℝ => d a) (L.comp_right_fderiv (f := f) (x := x))

theorem christoffel_pull (L : E₄ ≃L[ℝ] E₄) (G : MetricField) (x a b c : E₄) :
    christoffel (ChartCurvature.pull L G) x a b c = christoffel (tensor G) (L x) (L a) (L b) (L c) := by
  unfold christoffel
  simp only [ChartCurvature.pull,L.fderiv,tensor,ContinuousLinearEquiv.coe_coe]
  rw [dir_comp L (fun y => G y (L b) (L c)),dir_comp L (fun y => G y (L a) (L c)),
    dir_comp L (fun y => G y (L a) (L b))]

theorem principal_pull (L : E₄ ≃L[ℝ] E₄) (G : MetricField) (x a b : E₄) :
    principalCurvature (ChartCurvature.pull L G) x a b = principalCurvature (tensor G) (L x) (L a) (L b) := by
  unfold principalCurvature
  simp only [ChartCurvature.pull,L.fderiv,tensor,ContinuousLinearEquiv.coe_coe]
  rw [dir_comp L (fun y => G y (L a) (L b)),dir_comp L (fun y => G y (L b) (L b)),
    dir_comp L (fun y => G y (L a) (L a))]
  rw [dir_comp L (direction (L b) _),dir_comp L (direction (L a) _),dir_comp L (direction (L b) _)]

private theorem dir_metric {G : MetricField} {x : E₄} (hg : DifferentiableAt ℝ G x) (a b c : E₄) :
    direction a (fun y => G y b c) x = fderiv ℝ G x a b c := by
  have h := ((hg.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)).fderiv
  simpa [direction] using congrArg (fun d : E₄ →L[ℝ] ℝ => d a) h

def connectionCovector (G : MetricField) (x a b : E₄) : E₄ →ₗ[ℝ] ℝ where
  toFun c := (fderiv ℝ G x a b c + fderiv ℝ G x b a c - fderiv ℝ G x c a b)/2
  map_add' c d := by simp [map_add]; ring
  map_smul' r c := by simp [map_smul]; ring

theorem connection_eq {G : MetricField} {x : E₄} (hg : DifferentiableAt ℝ G x) (a b c : E₄) :
    christoffel (tensor G) x a b c = connectionCovector G x a b c := by
  simp only [christoffel,tensor,dir_metric hg,connectionCovector,LinearMap.coe_mk,AddHom.coe_mk]

theorem contract_as_sum {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v w : ι → ℝ) :
    v ⬝ᵥ M *ᵥ w = ∑ i, ∑ j, M i j * (v i * w j) := by
  simp only [dotProduct,mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The coordinate curvature formula is natural under any continuous linear
equivalence, at every coordinate point. The bilinear field need only be
differentiable at the image point for the Christoffel covectors to be linear. -/
theorem curvature_pull (L : E₄ ≃L[ℝ] E₄) {G : MetricField} (x : E₄)
    (hg : DifferentiableAt ℝ G (L x)) (X Y : E₄) :
    coordinateCurvature (ChartCurvature.pull L G) x X Y =
      coordinateCurvature (tensor G) (L x) (L X) (L Y) := by
  let P := basisChange L
  let M := metricMatrix (tensor G) (L x)
  have hP : IsUnit P.det := L.toLinearEquiv.isUnit_det coordBasis coordBasis
  have pair (v w : E₄ →ₗ[ℝ] ℝ) :
      (∑ i, ∑ j, ((Pᵀ*M*P)⁻¹ i j) * (v (L (coordBasis i)) * w (L (coordBasis j)))) =
        ∑ i, ∑ j, M⁻¹ i j * (v (coordBasis i) * w (coordBasis j)) := by
    have h := inverse_contraction P M hP (components v) (components w)
    rw [← components_comp,← components_comp,contract_as_sum,contract_as_sum] at h
    exact h
  unfold coordinateCurvature
  rw [principal_pull,matrix_pull]
  simp only [christoffel_pull,connection_eq hg,mul_sub,Finset.sum_sub_distrib]
  rw [pair,pair]

/-- Specialization to the centre of a coordinate chart. -/
theorem curvature_pull_zero (L : E₄ ≃L[ℝ] E₄) {G : MetricField} (hg : DifferentiableAt ℝ G 0) (X Y : E₄) :
    coordinateCurvature (ChartCurvature.pull L G) 0 X Y = coordinateCurvature (tensor G) 0 (L X) (L Y) := by
  simpa only [map_zero] using curvature_pull L (G := G) 0 (by simpa using hg) X Y

end Petersen.LinearCoordinates
