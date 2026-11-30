import Petersen.SmoothFamilyTensors
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Global Cartesian blocks for the perturbed metric

The auxiliary radial line carries its Euclidean form, with zero cross term
against the tangent plane. Thus the completed metric restricts to the
prescribed tangent blocks and its full horizontal lift is tangent.
-/

noncomputable section
namespace Petersen.MetricFamily
open Background Perturbation Matrix
open scoped Matrix Manifold

local notation "T" => Background.Total
local notation "V₃" => Background.Vec
abbrev Block₃ := Matrix (Fin 3) (Fin 3) ℝ

def tangentProjection (n : V₃) : V₃ →ₗ[ℝ] V₃ :=
  LinearMap.id - (dotProductBilin ℝ ℝ n).smulRight n

theorem tangentProjection_apply (n v : V₃) : tangentProjection n v = v - (n ⬝ᵥ v) • n := rfl

def baseTensor (t c s : ℝ) (p : V₃) : LinearMap.BilinForm ℝ V₃ :=
  let round := (2*(1+t))⁻¹ • (dotProductBilin ℝ ℝ : LinearMap.BilinForm ℝ V₃)
  let W := ez ⨯₃ p
  let β := round W
  round + (s*c + s^2*c^2*β W) • β.smulRight β

theorem baseTensor_apply (t c s : ℝ) (p x y : V₃) : baseTensor t c s p x y = base p t c s x y := by
  simp [baseTensor, base, baseRound, LinearMap.smulRight_apply, smul_eq_mul, div_eq_inv_mul]
  ring

def prescribedTensor {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (s : ℝ) (p : Petersen.Total) : Tensor :=
  let P := Cheeger.ambientPoint p
  (Cheeger.ambientForm t P).toLinearMap₁₂ + s • first P ht a +
    s^2 • second P ht a (f p) + s^3 • third P ht (f p)

theorem prescribedTensor_apply {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (s : ℝ) (p : Petersen.Total) (v w : T) :
    prescribedTensor ht a f s p v w =
      metric (Cheeger.ambientPoint p) ht v w + s*first (Cheeger.ambientPoint p) ht a v w +
      s^2*second (Cheeger.ambientPoint p) ht a (f p) v w + s^3*third (Cheeger.ambientPoint p) ht (f p) v w := by
  simp [prescribedTensor, Cheeger.ambientForm_apply ht, smul_eq_mul]

theorem prescribedTensor_symmetric {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (s : ℝ) (p : Petersen.Total) (v w : T) :
    prescribedTensor ht a f s p v w = prescribedTensor ht a f s p w v := by
  rw [prescribedTensor_apply, prescribedTensor_apply, metric_symmetric _ _ v w,
    first_swap _ _ _ v w, second_swap _ _ _ _ v w, third_swap _ _ _ v w]

variable {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (s : ℝ) (p : Petersen.Total)

def baseMatrix (t c s : ℝ) (p : Sphere₂) : Block₃ :=
  (baseTensor t c s (Cheeger.point p)).toMatrix'

def mixedMatrix : Block₃ :=
  ((prescribedTensor ht a f s p).comp (LinearMap.inl ℝ V₃ V₃)
    ((LinearMap.inr ℝ V₃ V₃).comp (tangentProjection (Cheeger.point p.2)))).toMatrix'

def vertMatrix : Block₃ :=
  let n := Cheeger.point p.2
  let j := (LinearMap.inr ℝ V₃ V₃).comp (tangentProjection n)
  (((prescribedTensor ht a f s p).comp j j) + (dotProductBilin ℝ ℝ n).smulRight (dotProductBilin ℝ ℝ n)).toMatrix'

private theorem pair_toMatrix (g : LinearMap.BilinForm ℝ V₃) (v w : V₃) :
    Schur.pair g.toMatrix' v w = g v w := by
  rw [Schur.pair, ← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']

theorem baseMatrix_pair (v w : V₃) : Schur.pair (baseMatrix t a.c s p.1) v w =
    base (Cheeger.point p.1) t a.c s v w := by rw [baseMatrix, pair_toMatrix, baseTensor_apply]

theorem mixedMatrix_pair (v w : V₃) : Schur.pair (mixedMatrix ht a f s p) v w =
    prescribedTensor ht a f s p (v,0) (0, tangentProjection (Cheeger.point p.2) w) := by
  rw [mixedMatrix, pair_toMatrix]
  rfl

theorem vertMatrix_pair (v w : V₃) : Schur.pair (vertMatrix ht a f s p) v w =
    prescribedTensor ht a f s p (0,tangentProjection (Cheeger.point p.2) v)
      (0,tangentProjection (Cheeger.point p.2) w) +
    (Cheeger.point p.2 ⬝ᵥ v) * (Cheeger.point p.2 ⬝ᵥ w) := by
  rw [vertMatrix, pair_toMatrix]
  rfl

theorem pair_single (g : Block₃) (i j : Fin 3) :
    Schur.pair g (Pi.single i 1) (Pi.single j 1) = g i j := by
  simp [Schur.pair, single_dotProduct]

theorem baseMatrix_symm (t c s : ℝ) (q : Sphere₂) : (baseMatrix t c s q).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp [baseMatrix, baseTensor_apply, base, baseRound, Pi.single_apply, eq_comm]
  ring

theorem vertMatrix_symm : (vertMatrix ht a f s p).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [← pair_single (vertMatrix ht a f s p) j i, ← pair_single (vertMatrix ht a f s p) i j, vertMatrix_pair, vertMatrix_pair,
    prescribedTensor_symmetric, mul_comm]

include ht in
theorem baseMatrix_positive (q : Sphere₂) : Schur.StrictlyPositive (baseMatrix t a.c s q) := by
  intro x hx
  rw [baseMatrix, pair_toMatrix, baseTensor_apply]
  apply lt_of_lt_of_le _ (base_lower _ ht _ _ _)
  have he : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun hz =>
    hx (dotProduct_self_eq_zero.mp hz.symm)
  exact mul_pos (by norm_num) (div_pos he (by linarith))

theorem orthogonal_radial (x : V₃) : Schur.pair (mixedMatrix ht a f s p) x (Cheeger.point p.2) = 0 := by
  rw [mixedMatrix_pair, tangentProjection_apply, Cheeger.point_unit, one_smul, sub_self]
  change prescribedTensor ht a f s p (x, 0) 0 = 0
  exact map_zero _

theorem pair_radial (x : V₃) : Schur.pair (vertMatrix ht a f s p) x (Cheeger.point p.2) =
    Cheeger.point p.2 ⬝ᵥ x := by
  rw [vertMatrix_pair, tangentProjection_apply (Cheeger.point p.2) (Cheeger.point p.2),
    Cheeger.point_unit, one_smul, sub_self, mul_one]
  change prescribedTensor ht a f s p _ 0 + _ = _
  simp

theorem correction_tangent (hC : Schur.StrictlyPositive (vertMatrix ht a f s p)) (x : V₃) :
    Cheeger.point p.2 ⬝ᵥ Schur.correction (mixedMatrix ht a f s p) (vertMatrix ht a f s p) x = 0 := by
  let B := mixedMatrix ht a f s p
  let C := vertMatrix ht a f s p
  let base := baseMatrix t a.c s p.1
  let n := Cheeger.point p.2
  have he := Schur.horizontal_vertical base B C (vertMatrix_symm ht a f s p) hC.isUnit_det x n
  simp only [Schur.blockForm, Schur.horizontalLift] at he
  have hneg : Schur.pair C (-Schur.correction B C x) n = -(n ⬝ᵥ Schur.correction B C x) := by
    rw [pair_radial, dotProduct_neg]
  rw [hneg, orthogonal_radial] at he
  simpa [Schur.pair] using he

end Petersen.MetricFamily
