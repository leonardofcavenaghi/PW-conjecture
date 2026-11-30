import Petersen.CertificateRiemannCoefficients
import Petersen.CertificateMixedPrincipal
import Petersen.CertificateChristoffel

/-! # The principal part of the actual curvature variation -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix RayDerivatives Filter Topology
open scoped ContDiff Matrix

def ddJet (J : Vec → Fin 4 → Fin 4 → Jet₂) (i j k l : Fin 4) :=
  (J (basisDir k+basisDir l) i j).quadratic-(J (basisDir k) i j).quadratic-(J (basisDir l) i j).quadratic

def principalJet (J : Vec → Fin 4 → Fin 4 → Jet₂) (i j k l : Fin 4) :=
  (ddJet J i l j k+ddJet J j k i l-ddJet J i k j l-ddJet J j l i k)/2

theorem coeff_DD (m : ℕ) {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    coeffAt m (fun q=>rayDD ax c s q i j k l) =
      coeffAt m (spatialCoeff ax c s (basisDir k+basisDir l) i j 2)-
      coeffAt m (spatialCoeff ax c s (basisDir k) i j 2)-coeffAt m (spatialCoeff ax c s (basisDir l) i j 2) := by
  let hs := spatialCoeff_smooth h ax
  simp only [rayDD,coeffAt_sub m ((hs _ _ _ 2).sub (hs _ _ _ 2)) (hs _ _ _ 2),
    coeffAt_sub m (hs _ _ _ 2) (hs _ _ _ 2)]

theorem coeff_principal (m : ℕ) {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    coeffAt m (fun q=>rayPrincipal ax c s q i j k l) =
      (coeffAt m (fun q=>rayDD ax c s q i l j k)+coeffAt m (fun q=>rayDD ax c s q j k i l)-
       coeffAt m (fun q=>rayDD ax c s q i k j l)-coeffAt m (fun q=>rayDD ax c s q j l i k))/2 := by
  let hs := rayDD_smooth h ax
  simp only [rayPrincipal,coeffAt_div,coeffAt_sub m (((hs i l j k).add (hs j k i l)).sub (hs i k j l)) (hs j l i k),
    coeffAt_sub m ((hs i l j k).add (hs j k i l)) (hs i k j l),coeffAt_add m (hs i l j k) (hs j k i l)]

theorem principal_coeff_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    coeffAt 0 (fun q=>rayPrincipal ax c s q i j k l)=principalJet (metricJet c s) i j k l := by
  simp only [coeff_principal 0 h,coeff_DD 0 h,show ∀ d a b, coeffAt 0 (spatialCoeff ax c s d a b 2) =
    (metricJet c s d a b).quadratic from fun d a b=>spatial_coeff_zero h ax d a b 2]
  rfl

theorem principal_coeff_one {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    coeffAt 1 (fun q=>rayPrincipal ax c s q i j k l)=principalJet (firstTensor ax.channel c s) i j k l := by
  simp only [coeff_principal 1 h,coeff_DD 1 h,show ∀ d a b, coeffAt 1 (spatialCoeff ax c s d a b 2) =
    (firstTensor ax.channel c s d a b).quadratic from fun d a b=>spatial_coeff_one h ax d a b 2]
  rfl

theorem principal_coeff_two {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    coeffAt 2 (fun q=>rayPrincipal ax c s q i j k l)=principalSecond ax c s i j k l := by
  simp only [coeff_principal 2 h,coeff_DD 2 h,show ∀ d a b, coeffAt 2 (spatialCoeff ax c s d a b 2) =
    (assembledSecond ax c s d a b).quadratic from fun d a b=>spatial_coeff_two h ax d a b 2]
  rfl

theorem rayMatrix_coeff_one {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j : Fin 4) :
    coeffAt 1 (fun q=>rayMatrix ax c s q i j) = (firstTensor ax.channel c s 0 i j).value :=
  (coeffAt_one _).trans (chart_first h ax 0 i j).value_zero.symm

theorem rayInverse_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    (rayMatrix ax c s 0)⁻¹ = Matrix.of (cometric c s) := by
  rw [rayMatrix_zero h]
  apply Matrix.inv_eq_right_inv
  exact BackgroundCurvature.gram_inverse (by linarith [h.sin_sq,h.cos_sq])

theorem rayInverse_coeff_one {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j : Fin 4) :
    coeffAt 1 (fun q=>(rayMatrix ax c s q)⁻¹ i j) = firstInverse ax c s i j := by
  let A : Matrix (Fin 4) (Fin 4) smoothAtZero :=
    Matrix.of fun i j=>⟨fun q=>rayMatrix ax c s q i j,rayMatrix_smooth h ax i j⟩
  let V : Matrix (Fin 4) (Fin 4) smoothAtZero :=
    Matrix.of fun i j=>⟨fun q=>(rayMatrix ax c s q)⁻¹ i j,rayInverse_smooth h ax i j⟩
  have hdet : ∀ᶠ q in 𝓝 0, IsUnit (rayMatrix ax c s q).det := by
    have hd : ContinuousAt (fun q=>(rayMatrix ax c s q).det) 0 :=
      continuous_id.matrix_det.continuousAt.comp (continuousAt_pi.mpr fun i=>
        continuousAt_pi.mpr fun j=>(rayMatrix_smooth h ax i j).continuousAt)
    exact (hd.eventually_ne (rayMatrix_unit h ax).ne_zero).mono fun _ hx=>isUnit_iff_ne_zero.mpr hx
  have hA (i j) : ((A*V) i j).val =ᶠ[𝓝 0] ((1 : Matrix (Fin 4) (Fin 4) smoothAtZero) i j).val := by
    filter_upwards [hdet] with q hq
    have he := congrArg (fun M : Mat₄=>M i j) ((rayMatrix ax c s q).mul_nonsing_inv hq)
    by_cases hh : i=j <;> simpa [A,V,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ,hh] using he
  have hz : matrixCoeff 0 (taylor.mapMatrix A) = rayMatrix ax c s 0 := by
    ext a b
    exact (taylor_coeff (A a b) 0).trans (coeffAt_zero _)
  have hzero : matrixCoeff 0 (taylor.mapMatrix V) = (rayMatrix ax c s 0)⁻¹ := by
    ext a b
    exact (taylor_coeff (V a b) 0).trans (coeffAt_zero _)
  have hone : matrixCoeff 1 (taylor.mapMatrix A) = Matrix.of (fun i j=>(firstTensor ax.channel c s 0 i j).value) := by
    ext a b
    exact (taylor_coeff (A a b) 1).trans (rayMatrix_coeff_one h ax a b)
  have eqn := inverse_coefficient (taylor.mapMatrix A) (taylor.mapMatrix V) (taylor_matrix_inverse A V hA)
    (hz ▸ rayMatrix_unit h ax) 0
  simp only [Finset.antidiagonal_zero,Finset.sum_singleton,zero_add,hz,hzero,hone,rayInverse_zero h ax] at eqn
  calc
    _ = matrixCoeff 1 (taylor.mapMatrix V) i j := (taylor_coeff (V i j) 1).symm
    _ = _ := by
      rw [eqn]
      change (∑ a, -(cometric c s i a) * (∑ b, (firstTensor ax.channel c s 0 a b).value * cometric c s b j)) =
        -(∑ a, ∑ b, cometric c s i a * (firstTensor ax.channel c s 0 a b).value * cometric c s b j)
      simp_rw [neg_mul, Finset.mul_sum, ← mul_assoc, Finset.sum_neg_distrib]

end Petersen.Certificate.BackgroundJets
