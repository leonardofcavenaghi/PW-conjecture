import Petersen.BackgroundTimeBound
import Petersen.CenteredCoordinates
import Petersen.Schur

/-! # Zero planes and nondegeneracy in the background coordinate metric -/

noncomputable section
open Matrix Manifold Filter Topology
open scoped ContDiff Matrix
namespace Petersen.RotationExpansion
open SphereChart FlatCoordinates
local notation "V" => Background.Vec

/-- Background angular plane in the canonical tangent chart coordinates. -/
def angularTangent (p : Petersen.Total) (b : V) : Submodule ℝ E₄ :=
  (Background.angularPlane (Cheeger.ambientPoint p) b).comap (Cheeger.ambientD p).toLinearMap

theorem chartCurvature_eq (g : TotalMetric) (p : Petersen.Total) (a b : E₄) :
    coordinateCurvature (tensor (chartField g p)) 0 a b = curvatureNumerator g p a b := by
  unfold curvatureNumerator
  rw [center_eq_zero]
  rfl

theorem angular_zero {t : ℝ} (ht : 0<t) (p : Petersen.Total) (b : V) (hb : Background.Equatorial (Cheeger.ambientPoint p) b)
    {X Y : E₄} (hX : X ∈ angularTangent p b) (hY : Y ∈ angularTangent p b) :
    coordinateCurvature (tensor (chartField (Cheeger.totalMetric ht) p)) 0 X Y = 0 := by
  rw [chartCurvature_eq,(BackgroundTime.intrinsic_bracketEnergy ht p X Y).2]
  let P := Cheeger.ambientPoint p
  let S := Background.cometricEquiv P ht
  let B := Background.angularPlane P b
  have h (X : E₄) (hx : X ∈ angularTangent p b) : BackgroundTime.flatVector ht p X ∈ B := by
    have he : B.map S.toLinearMap = B := Background.map_cometric_angularPlane hb ht
    change Cheeger.ambientD p X ∈ B at hx
    rw [←he] at hx
    obtain ⟨v,hv,hvx⟩ := hx
    change S v = _ at hvx
    change S.symm _ ∈ B
    rw [←hvx,S.symm_apply_apply]
    exact hv
  obtain ⟨a,c,ha⟩ := Background.mem_angularPlane.mp (h X hX)
  obtain ⟨d,e,hd⟩ := Background.mem_angularPlane.mp (h Y hY)
  rw [←ha,←hd]
  dsimp only [P]
  unfold Background.bracketEnergy
  rw [Background.angular_momentum hb,Background.angular_momentum hb]
  simp [Background.angular]

/-- A symmetric positive-definite coordinate metric has invertible Gram matrix. -/
theorem field_matrix_regular (M : MetricField) (x : E₄)
    (hs : ∀ u v, M x u v = M x v u) (hp : ∀ v : E₄, v ≠ 0 → 0 < M x v v) :
    IsUnit (metricMatrix (tensor M) x).det := by
  apply Schur.StrictlyPositive.isUnit_det
  intro v hv
  let w := coordBasis.equivFun.symm v
  have hw : w ≠ 0 := fun he => hv (coordBasis.equivFun.symm.injective <| he.trans (map_zero _).symm)
  let m := M x
  have hh : 0 < m w w := hp w hw
  rw [show w = ∑ i, v i • coordBasis i from coordBasis.equivFun_symm_apply v] at hh
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum] at hh
  apply lt_of_lt_of_eq hh
  simp only [Schur.pair,metricMatrix,Matrix.of_apply,tensor,dotProduct,mulVec,Finset.mul_sum,m]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  exact (congrArg (fun r : ℝ => v i*(v j*r)) (hs (coordBasis j) (coordBasis i))).trans
    (by ring)

set_option maxHeartbeats 1000000 in
theorem chartMetric_regular (g : TotalMetric) (p : Petersen.Total) :
    IsUnit (metricMatrix (tensor (chartField g p)) 0).det := by
  let e := extChartAt totalModel p
  have h0 : e.symm 0 = p := by rw [←center_eq_zero p]; exact extChartAt_to_inv p
  have hr : Set.range totalModel = Set.univ := by rw [ModelWithCorners.range_prod]; simp
  have hi := mfderivWithin_range_extChartAt_symm (I := totalModel) (x := p)
  rw [hr,mfderivWithin_univ,center_eq_zero] at hi
  have he (v w : E₄) : tensor (chartField g p) 0 v w = g.inner p v w := by
    change g.inner (e.symm 0) (mfderiv 𝓘(ℝ,E₄) totalModel e.symm 0 v)
      (mfderiv 𝓘(ℝ,E₄) totalModel e.symm 0 w) = _
    simp only [e] at h0 ⊢
    rw [hi,h0]; rfl
  apply field_matrix_regular
  · intro a b
    exact (he a b).trans ((g.symm p a b).trans (he b a).symm)
  · intro a ha
    exact (g.pos p a ha).trans_eq (he a a).symm

end Petersen.RotationExpansion
