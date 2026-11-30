import Petersen.CoordinateChangeJets

/-! # Curvature naturality for nonlinear coordinate changes -/

noncomputable section
open Matrix
open scoped Matrix ContDiff
namespace Petersen.ChartCurvature
open FlatCoordinates LinearCoordinates

private theorem shifted_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hs : M.IsSymm) (hn : IsUnit M.det) (v w u z : ι → ℝ) :
    (v + M *ᵥ u) ⬝ᵥ M⁻¹ *ᵥ (w + M *ᵥ z) =
      v ⬝ᵥ M⁻¹ *ᵥ w + v ⬝ᵥ z + w ⬝ᵥ u + u ⬝ᵥ M *ᵥ z := by
  have commute (a b : ι → ℝ) : (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ M *ᵥ b :=
    (dotProduct_comm _ _).trans (by simpa only [hs.eq] using dotProduct_transpose_mulVec M b a)
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hn,Matrix.one_mulVec,
    add_dotProduct,dotProduct_add,dotProduct_add,commute,commute,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hn,Matrix.one_mulVec,dotProduct_comm u w]
  ring

private def coeffs (u : E₄) (i : FrameIndex) := coordBasis.repr u i

private theorem eval_coeffs (v : E₄ →ₗ[ℝ] ℝ) (u : E₄) :
    components v ⬝ᵥ coeffs u = v u := by
  have h := congrArg v (coordBasis.sum_repr u)
  simpa only [components,coeffs,dotProduct,map_sum,map_smul,smul_eq_mul,mul_comm] using h

private theorem flat_components (G : MetricField) (x u : E₄) (hs : ∀ v w, G x v w = G x w v) :
    components ((G x u).toLinearMap) = metricMatrix (tensor G) x *ᵥ coeffs u := by
  funext i
  change G x u (coordBasis i) = components ((G x (coordBasis i)).toLinearMap) ⬝ᵥ coeffs u
  rw [eval_coeffs]; exact hs _ _

/-- The unnormalized sectional curvature transforms tensorially under any smooth
map whose differential is invertible at the evaluation point. -/
theorem curvature_change {F : E₄ → E₄} {G : MetricField}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hsym : ∀ x a b, G x a b = G x b a)
    (x : E₄) (L : E₄ ≃L[ℝ] E₄) (hL : fderiv ℝ F x = L.toContinuousLinearMap)
    (hn : IsUnit (metricMatrix (tensor G) (F x)).det) (a b : E₄) :
    coordinateCurvature (pull F G) x a b = coordinateCurvature (tensor G) (F x) (L a) (L b) := by
  let M := metricMatrix (tensor G) (F x)
  let m := G (F x)
  let P := basisChange L
  let S (u v : E₄) := d u (d v F) x
  let Γ (u v : E₄) := connectionCovector G (F x) (L u) (L v)
  let W (u v : E₄) := Γ u v + (m (S u v)).toLinearMap
  have hJ (k : E₄) : d k F x = L k := by simp [d,hL]
  have hmat : metricMatrix (pull F G) x = Pᵀ * M * P := by
    have hm := matrix_pull L (fun _ => G (F x)) x
    convert hm using 1
    ext i j
    simp [metricMatrix,pull,hL,L.fderiv]
  have hP : IsUnit P.det := L.toLinearEquiv.isUnit_det coordBasis coordBasis
  have hM : M.IsSymm := by ext i j; exact hsym _ _ _
  have hin (u v : E₄ →ₗ[ℝ] ℝ) :
      (∑ i, ∑ j, ((Pᵀ*M*P)⁻¹ i j)*(u (L (coordBasis i))*v (L (coordBasis j)))) =
        components u ⬝ᵥ M⁻¹ *ᵥ components v := by
    have h := inverse_contraction P M hP (components u) (components v)
    rw [←components_comp,←components_comp,contract_as_sum] at h
    exact h
  have hΓ (u v z : E₄) : christoffel (pull F G) x u v z = W u v (L z) := by
    rw [christoffel_change hF hG hsym, hJ,hJ,hJ,connection_eq (hG.differentiable (by simp) _)]
    rfl
  have hW (u v : E₄) : components (W u v) = components (Γ u v) + M *ᵥ coeffs (S u v) := by
    rw [←flat_components G (F x) (S u v) (hsym _)]
    rfl
  have hS (u v p q : E₄) : coeffs (S u v) ⬝ᵥ M *ᵥ coeffs (S p q) = m (S u v) (S p q) := by
    rw [←flat_components G (F x) (S p q) (hsym _),dotProduct_comm,eval_coeffs]
    exact hsym _ _ _
  have hpr := principal_change hF hG hsym x a b
  dsimp only at hpr
  simp only [hJ,connection_eq (hG.differentiable (by simp) _)] at hpr
  unfold coordinateCurvature
  simp only [hmat,hΓ,mul_sub,Finset.sum_sub_distrib,hin,
    connection_eq (hG.differentiable (by simp) _)]
  rw [hpr,hW,hW,hW,shifted_pair hM hn,shifted_pair hM hn]
  simp only [hS,eval_coeffs,contract_as_sum]
  dsimp [Γ,m,S,components,M]
  ring

end Petersen.ChartCurvature
