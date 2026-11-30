import Petersen.CertificateRiemannPrincipal
import Petersen.CertificateAxisCurvature

/-! # The Taylor series of the real curvature has the certificate components -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Filter Topology Matrix Jet₂
open scoped Matrix ContDiff

def inverseCoeff (ax : Axis) (c s : ℝ) (n : ℕ) (i j : Fin 4) :=
  coeffAt n (fun q=>(rayMatrix ax c s q)⁻¹ i j)
def gammaCoeff (ax : Axis) (c s : ℝ) (n : ℕ) (i j k : Fin 4) :=
  coeffAt n (fun q=>rayGamma ax c s q i j k)

theorem curvature_convolution {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (n : ℕ) (i j k l : Fin 4) :
    coeffAt n (fun q=>rayRiemann ax c s q i j k l) = coeffAt n (fun q=>rayPrincipal ax c s q i j k l)+
      ∑ a, ∑ b, ∑ u ∈ Finset.antidiagonal n, inverseCoeff ax c s u.1 a b *
        (∑ v ∈ Finset.antidiagonal u.2,
          (gammaCoeff ax c s v.1 i l a*gammaCoeff ax c s v.2 j k b-
           gammaCoeff ax c s v.1 i k a*gammaCoeff ax c s v.2 j l b)) := by
  let G q := rayGamma ax c s q
  let I q := (rayMatrix ax c s q)⁻¹
  have hg := rayGamma_smooth h ax
  have hi := rayInverse_smooth h ax
  let K (a b : Fin 4) (q : ℝ) := G q i l a*G q j k b-G q i k a*G q j l b
  have hk (a b) : RegularRay (K a b) := ((hg _ _ _).mul (hg _ _ _)).sub ((hg _ _ _).mul (hg _ _ _))
  have hv (a b) := (hi a b).mul (hk a b)
  have hu (a) := ContDiffAt.sum (s:=Finset.univ) (fun b _=>hv a b)
  change coeffAt n (fun q=>rayPrincipal ax c s q i j k l + ∑ a, ∑ b,I q a b*K a b q) = _
  rw [coeffAt_add n (rayPrincipal_smooth h ax i j k l) (ContDiffAt.sum (s:=Finset.univ) fun a _=>hu a)]
  congr 1
  rw [coeffAt_sum n Finset.univ (fun a _=>hu a)]
  apply Finset.sum_congr rfl
  intro a _
  rw [coeffAt_sum n Finset.univ (fun b _=>hv a b)]
  apply Finset.sum_congr rfl
  intro b _
  rw [coeffAt_mul n (hi a b) (hk a b)]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  change coeffAt u.2 (fun q=>rayGamma ax c s q i l a*rayGamma ax c s q j k b-
    rayGamma ax c s q i k a*rayGamma ax c s q j l b) = _
  rw [coeffAt_sub _ ((hg _ _ _).mul (hg _ _ _)) ((hg _ _ _).mul (hg _ _ _)),
    coeffAt_mul _ (hg _ _ _) (hg _ _ _),coeffAt_mul _ (hg _ _ _) (hg _ _ _),Finset.sum_sub_distrib]
  rfl

theorem inverseCoeff_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j : Fin 4) :
    inverseCoeff ax c s 0 i j = cometric c s i j := by
  rw [inverseCoeff,coeffAt_zero,rayInverse_zero h ax]
  rfl

theorem invCoeff_one {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j : Fin 4) :
    inverseCoeff ax c s 1 i j=firstInverse ax c s i j := rayInverse_coeff_one h ax i j

theorem gamCoeff_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k : Fin 4) :
    gammaCoeff ax c s 0 i j k=gamma c s i j k := gamma_coeff_zero h ax i j k
theorem gamCoeff_one {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k : Fin 4) :
    gammaCoeff ax c s 1 i j k=firstGamma ax.channel c s i j k := gamma_coeff_one h ax i j k
theorem gamCoeff_two {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k : Fin 4) :
    gammaCoeff ax c s 2 i j k=gammaSecond ax c s i j k := gamma_coeff_two h ax i j k

theorem rayRiemann_coeff_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    PowerSeries.coeff 0 (rayRiemannSeries h ax i j k l) = riemann c s i j k l := by
  rw [coeff_rayRiemannSeries,curvature_convolution h,principal_coeff_zero h]
  simp only [Finset.antidiagonal_zero,Finset.sum_singleton,gamCoeff_zero h,inverseCoeff_zero h]
  rfl

theorem rayRiemann_coeff_one {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    PowerSeries.coeff 1 (rayRiemannSeries h ax i j k l) =
      riemannFirst ax.channel c s (firstInverse ax c s) i j k l := by
  rw [coeff_rayRiemannSeries,curvature_convolution h,principal_coeff_one h]
  change _ = principalJet (firstTensor ax.channel c s) i j k l + _
  congr 1
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  norm_num only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,Nat.reduceSub,Nat.sub_zero, gamCoeff_zero h,gamCoeff_one h,
    inverseCoeff_zero h,invCoeff_one h]
  ring

theorem rayRiemann_coeff_two {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    PowerSeries.coeff 2 (rayRiemannSeries h ax i j k l) =
      riemannSecond ax c s (inverseCoeff ax c s 2) i j k l := by
  rw [coeff_rayRiemannSeries,curvature_convolution h,principal_coeff_two h]
  change _ = principalSecond ax c s i j k l + _
  congr 1
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  norm_num only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,Nat.reduceSub,Nat.sub_zero,gamCoeff_zero h,gamCoeff_one h,gamCoeff_two h,
    inverseCoeff_zero h,invCoeff_one h]
  ring

end Petersen.Certificate.BackgroundJets
