import Petersen.CertificateRiemannSeries
import Petersen.CertificateRiemannPrincipalThree

/-! # The third angular curvature coefficient of the exact Schur family -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

private theorem firstGamma_swap {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k : Fin 4) :
    firstGamma ax.channel c s i j k=firstGamma ax.channel c s j i k := by
  have hc : c^2+s^2=1 := by linarith [h.sin_sq,h.cos_sq]
  have hs : realFirstRay ax.channel c s (basisDir k) i j = realFirstRay ax.channel c s (basisDir k) j i :=
    funext fun t=>rayLinear_symmetric ax c s (basisDir k) t i j
  have he := firstTensor_correct hc ax.channel (basisDir k) i j
  rw [hs] at he
  have hj := he.unique (firstTensor_correct hc ax.channel (basisDir k) j i)
  simp only [firstGamma,hj,add_comm]

/-- At the flat angular plane the background first-kind Christoffel symbols
vanish. Consequently only the first inverse variation and the first two
connection variations survive in the cubic Riemann coefficient. -/
theorem rayRiemann_raw_three {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    PowerSeries.coeff 3 (rayRiemannSeries h ax 0 2 0 2) = thirdRaw ax c s := by
  have g00 (b) : gamma c s 0 0 b = 0 := gamma_angular h 0 0 b
  have g02 (b) : gamma c s 0 2 b = 0 := gamma_angular h 0 1 b
  have g20 (b) : gamma c s 2 0 b = 0 := gamma_angular h 1 0 b
  have g22 (b) : gamma c s 2 2 b = 0 := gamma_angular h 1 1 b
  have h20 (b) := firstGamma_swap h ax 2 0 b
  have k20 (b) : gammaSecond ax c s 2 0 b=gammaSecond ax c s 0 2 b :=
    (gammaTwo_reversed h ax b).trans (gammaTwo_eq h ax 1 b).symm
  rw [coeff_rayRiemannSeries,curvature_convolution h,principal_coeff_three_raw h]
  change _ = -(thirdUpper00 ax c s).quadratic + _
  congr 1
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  norm_num only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,Nat.reduceSub,Nat.sub_zero,gamCoeff_zero h,gamCoeff_one h,gamCoeff_two h,
    inverseCoeff_zero h,invCoeff_one h,g00,g02,g20,g22,h20,k20,zero_mul,mul_zero,sub_zero,add_zero]
  ring

end Petersen.Certificate.BackgroundJets
