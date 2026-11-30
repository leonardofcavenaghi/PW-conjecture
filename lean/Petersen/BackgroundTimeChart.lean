import Petersen.BackgroundTimeEntries
import Petersen.BackgroundCurvatureAssembly
import Petersen.BackgroundCurvatureFrame

/-! # Arbitrary-time intrinsic sectional curvature from the spatial metric jets -/

noncomputable section
namespace Petersen.BackgroundTime
open BackgroundCurvature Certificate Certificate.BackgroundJets SphereChart FlatCoordinates
open Certificate.CheegerCurvature (Ix pairs area)
open scoped ContDiff Matrix

def chartNumerator (a c s : ℝ) (x y : Coords) :=
  ∑ i : Ix, ∑ j : Ix, area x y (pairs i).1 (pairs i).2 * area x y (pairs j).1 (pairs j).2 *
    riemann a c s (pairs i).1 (pairs i).2 (pairs j).1 (pairs j).2

private theorem gram_inverse {a c s : ℝ} (ha : 1<a) (hc : c^2+s^2=1) :
    (Matrix.of fun i j => (metricJet a c s 0 i j).value) *
      (Matrix.of (cometric a c s) : Matrix Index Index ℝ) = 1 := by
  generalize hD : a*a-c*c = D
  have hd : 0<D := hD ▸ denom_pos ha (by nlinarith [sq_nonneg s])
  have hA : a+1 ≠ 0 := by linarith
  have hB : a-1 ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,metricJet,sphere,cometric,dot3,cross3,
      BackgroundJets.scalar,axisCorrection,reciprocal,time,
      (show ∀ v w : Jet₂, v+w=v.add w from fun _ _ => rfl),
      (show ∀ v w : Jet₂, v*w=v.mul w from fun _ _ => rfl),
      (show ∀ v w : Jet₂, v-w=v.sub w from fun _ _ => rfl),Jet₂.mul,Jet₂.add,Jet₂.sub,hD] <;>
    field_simp [hd.ne',hA,hB] <;> grind only

set_option maxHeartbeats 800000 in
/-- In the standard sphere frames the actual curvature numerator for every
positive Cheeger time equals the six-by-six Riemann contraction. -/
theorem intrinsic_eq_chart {a c s : ℝ} (ha : 1<a) (hc : c^2+s^2=1) (x y : Coords) :
    curvatureNumerator (Cheeger.totalMetric (time_pos ha)) (center hc)
      (chartChange hc (vector x)) (chartChange hc (vector y)) = chartNumerator a c s x y := by
  let g := Cheeger.totalMetric (time_pos ha)
  let G := field g hc
  have hray (d : Coords) (i j : Index) :
      HasJet (fun r => G (r • vector d) (axis i) (axis j)) (metricJet a c s d i j) := by
    have he : (fun r => G (r • vector d) (axis i) (axis j)) = realMetricRay a c s d i j := by
      funext r
      change field g hc _ _ _ = _
      rw [field_actual,realMetricRay_eq_metric ha hc]
      rw [show g = Cheeger.totalMetric (time_pos ha) from rfl,Cheeger.totalMetric_inner]
      unfold Cheeger.totalPair
      rw [param_column,param_column,param_ambient,vector_eq]
      rfl
    rw [he]
    exact metricJet_correct (denom_pos ha (by nlinarith [sq_nonneg s])).ne' d i j
  have hval (i j : Index) : G 0 (axis i) (axis j) = (metricJet a c s 0 i j).value := by
    obtain ⟨f,hf,hj⟩ := hray 0 i j
    rw [← hj]
    simp [Jet₂.ofSmooth,hf]
  have heq : metricMatrix (tensor G) 0 =
      (Matrix.of fun i j => (metricJet a c s 0 i j).value).submatrix idx idx := by
    ext i j; simpa [axis] using hval (idx i) (idx j)
  have hinv : (metricMatrix (tensor G) 0)⁻¹ = (Matrix.of (cometric a c s) : Matrix Index Index ℝ).submatrix idx idx := by
    apply Matrix.inv_eq_right_inv
    rw [heq,Matrix.submatrix_mul_equiv,gram_inverse ha hc,Matrix.submatrix_one_equiv]
  rw [← radial_curvature_in_frame g,← field_pull]
  apply curvature_of_jets (J:=metricJet a c s) (G:=G) (field_smooth g hc) _ hray (cometric a c s) _ x y
  · intro z u v
    change field g hc z u v = field g hc z v u
    rw [field_actual,field_actual,g.symm]
  · intro i j
    simp [hinv]

end Petersen.BackgroundTime
