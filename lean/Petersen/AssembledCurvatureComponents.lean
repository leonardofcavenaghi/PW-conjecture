import Petersen.CertificateRiemannRay
import Petersen.GraphConvolution

/-! # Curvature of the assembled metric from its spatial ray germs -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Petersen.BackgroundCurvature Petersen.Certificate.CheegerCurvature FlatCoordinates Matrix Filter Topology
open scoped ContDiff Matrix
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100
set_option maxHeartbeats 1200000

/-- At any deformation parameter for which the metric is realized, knowledge
of its ray germs gives all its real Riemann components. -/
theorem curvature_of_assembled_ray_germs {G : E₄ → Bil} (h : ContDiff ℝ ∞ G)
    (hs : ∀ z a b, G z a b = G z b a) (ax : Axis) (c s q : ℝ)
    (hray : ∀ d i j, (fun t : ℝ => G (t • vector d) (axis i) (axis j))
      =ᶠ[𝓝 0] fun t => chartSchurMetric ax c s d t q i j)
    (x y : Vec) :
    coordinateCurvature (tensor G) 0 (vector x) (vector y) =
      ∑ i : Fin 6, ∑ j : Fin 6, area x y (pairs i).1 (pairs i).2 * area x y (pairs j).1 (pairs j).2 *
        rayRiemann ax c s q (pairs i).1 (pairs i).2 (pairs j).1 (pairs j).2 := by
  let D : OneJet := fderiv ℝ G 0
  let H : TwoJet := fderiv ℝ (fderiv ℝ G) 0
  let M := metricMatrix (tensor G) 0
  have hD (d : Vec) (i j : Fin 4) :
      spatialCoeff ax c s d i j 1 q = D (vector d) (axis i) (axis j) := by
    unfold spatialCoeff coeffAt
    rw [← (hray d i j).iteratedDeriv_eq 1]
    simpa using (ray_jets h (vector d) (axis i) (axis j)).1
  have hH (d : Vec) (i j : Fin 4) :
      spatialCoeff ax c s d i j 2 q = H (vector d) (vector d) (axis i) (axis j)/2 := by
    unfold spatialCoeff coeffAt
    rw [← (hray d i j).iteratedDeriv_eq 2]
    norm_num [show iteratedDeriv 2 (fun t : ℝ => G (t • vector d) (axis i) (axis j)) 0 =
      H (vector d) (vector d) (axis i) (axis j) from (ray_jets h _ _ _).2]
  have hDD (i j k l : Fin 4) : H (axis k) (axis l) (axis i) (axis j) = rayDD ax c s q i j k l := by
    unfold rayDD
    simp only [hH,vector_add,vector_basis,map_add,ContinuousLinearMap.add_apply,H]
    rw [(h.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp; decide) (axis l) (axis k)]
    ring
  have hΓ (a b l : Fin 4) : connection D (axis a) (axis b) (idx.symm l) = rayGamma ax c s q a b l := by
    change (D (axis a) (axis b) (axis l) + D (axis b) (axis a) (axis l) -
      D (axis l) (axis a) (axis b))/2 = _
    simp [rayGamma,hD]
  have hval (i j : Fin 4) : G 0 (axis i) (axis j) = rayMatrix ax c s q i j := by
    simpa only [zero_smul,rayMatrix,Matrix.of_apply] using (hray 0 i j).eq_of_nhds
  have heq : M = (rayMatrix ax c s q).submatrix idx idx := by
    ext i j
    simpa [axis] using hval (idx i) (idx j)
  have hInv (i j : Fin 4) : M⁻¹ (idx.symm i) (idx.symm j) = (rayMatrix ax c s q)⁻¹ i j := by
    simp [heq,Matrix.inv_submatrix_equiv]
  have hM : Mᵀ = M := Matrix.ext fun i j => hs 0 (coordBasis j) (coordBasis i)
  have changeIndex (f : FrameIndex → ℝ) : ∑ i, f i = ∑ i, f (idx.symm i) := (idx.symm.sum_comp f).symm
  rw [jet_curvature h hs,double_wedge_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  change alternatingPart (curvatureFour D H M⁻¹) _ _ _ _ = _
  rw [alt_eq _ _ _ (by rw [Matrix.transpose_nonsing_inv,hM])]
  simp only [hDD,invPair_sum,rayRiemann,rayPrincipal,mul_sub,Finset.sum_sub_distrib]
  congr 2 <;> rw [changeIndex] <;> apply Finset.sum_congr rfl <;> intro k _ <;>
    rw [changeIndex] <;> apply Finset.sum_congr rfl <;> intro l _ <;> simp only [hInv,hΓ]

end Petersen.Certificate.BackgroundJets
