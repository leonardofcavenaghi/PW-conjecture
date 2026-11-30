import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel

/-! # The pointwise submersion condition

Section 3 of `main.pdf`. Use separate finite index types for the two tangent
spaces. The main identity completes the square for the full bilinear form,
so it applies to arbitrary pairs of tangent vectors.
-/

noncomputable section

namespace Petersen.Schur

open Matrix
open scoped Matrix

variable {H V : Type*} [Fintype H] [Fintype V] [DecidableEq V]

/-- The matrix pairing with the convention used for the blocks of the metric. -/
def pair {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ)
    (x : I → ℝ) (y : J → ℝ) : ℝ := x ⬝ᵥ A *ᵥ y

/-- A block form with mixed block `B` and lower left block `Bᵀ`. -/
def blockForm (A : Matrix H H ℝ) (B : Matrix H V ℝ) (C : Matrix V V ℝ)
    (x y : (H → ℝ) × (V → ℝ)) : ℝ :=
  pair A x.1 y.1 + pair B x.1 y.2 + pair B y.1 x.2 + pair C x.2 y.2

def correction (B : Matrix H V ℝ) (C : Matrix V V ℝ) (x : H → ℝ) : V → ℝ :=
  C⁻¹ *ᵥ Bᵀ *ᵥ x

def horizontalLift (B : Matrix H V ℝ) (C : Matrix V V ℝ) (x : H → ℝ) :
    (H → ℝ) × (V → ℝ) := (x, -correction B C x)

/-- Equation (5), the unique choice of upper left block for a given base metric. -/
def upperBlock (base : Matrix H H ℝ) (B : Matrix H V ℝ) (C : Matrix V V ℝ) :=
  base + B * C⁻¹ * Bᵀ

omit [Fintype H] in
/-- Recovering the prescribed base block by taking the Schur complement. -/
theorem upperBlock_iff (A base : Matrix H H ℝ) (B : Matrix H V ℝ) (C : Matrix V V ℝ) :
    A = upperBlock base B C ↔ A - B * C⁻¹ * Bᵀ = base := by
  exact (sub_eq_iff_eq_add).symm

private theorem pair_swap {I : Type*} [Fintype I] (C : Matrix I I ℝ) (hC : C.IsSymm)
    (x y : I → ℝ) : pair C x y = pair C y x := by
  simpa only [pair, hC.eq] using dotProduct_transpose_mulVec C x y

private theorem pair_correction (B : Matrix H V ℝ) (C : Matrix V V ℝ) (hC : IsUnit C.det)
    (x : H → ℝ) (v : V → ℝ) : pair C v (correction B C x) = pair B x v := by
  unfold pair correction
  rw [mulVec_mulVec (Bᵀ *ᵥ x) C C⁻¹, C.mul_nonsing_inv hC, one_mulVec,
    mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

theorem complete_square (base : Matrix H H ℝ) (B : Matrix H V ℝ) (C : Matrix V V ℝ)
    (hs : C.IsSymm) (hc : IsUnit C.det) (x y : (H → ℝ) × (V → ℝ)) :
    blockForm (upperBlock base B C) B C x y =
      pair base x.1 y.1 + pair C (x.2 + correction B C x.1) (y.2 + correction B C y.1) := by
  have hh : pair (B * C⁻¹ * Bᵀ) x.1 y.1 = pair B x.1 (correction B C y.1) := by
    simp [pair, correction, Matrix.mul_assoc]
  have he : pair (upperBlock base B C) x.1 y.1 =
      pair base x.1 y.1 + pair (B * C⁻¹ * Bᵀ) x.1 y.1 := by
    simp [upperBlock, pair, add_mulVec, dotProduct_add]
  have hd (u v w z : V → ℝ) :
      pair C (u + v) (w + z) = pair C u w + pair C u z + pair C v w + pair C v z := by
    simp only [pair, mulVec_add, add_dotProduct, dotProduct_add]
    abel
  unfold blockForm
  rw [he, hh, hd, pair_correction B C hc, pair_swap C hs (correction B C x.1) y.2,
      pair_correction B C hc, pair_swap C hs (correction B C x.1) (correction B C y.1),
      pair_correction B C hc]
  abel

@[simp] theorem projection_horizontalLift (B : Matrix H V ℝ) (C : Matrix V V ℝ) (x : H → ℝ) :
    (horizontalLift B C x).1 = x := rfl

/-- The lift is isometric for the prescribed metric on the base. -/
theorem horizontal_isometry (base : Matrix H H ℝ) (B : Matrix H V ℝ) (C : Matrix V V ℝ)
    (hs : C.IsSymm) (hc : IsUnit C.det) (x y : H → ℝ) :
    blockForm (upperBlock base B C) B C (horizontalLift B C x) (horizontalLift B C y) =
      pair base x y := by
  rw [complete_square base B C hs hc]
  simp [horizontalLift, pair]

/-- The lifted vectors are perpendicular to the vertical space. -/
theorem horizontal_vertical (base : Matrix H H ℝ) (B : Matrix H V ℝ) (C : Matrix V V ℝ)
    (hs : C.IsSymm) (hc : IsUnit C.det) (x : H → ℝ) (v : V → ℝ) :
    blockForm (upperBlock base B C) B C (horizontalLift B C x) (0, v) = 0 := by
  rw [complete_square base B C hs hc]
  simp [horizontalLift, pair]

/-- Strict positivity of a quadratic form in coordinates. -/
def StrictlyPositive {I : Type*} [Fintype I] (A : Matrix I I ℝ) : Prop :=
  ∀ x ≠ 0, 0 < pair A x x

theorem StrictlyPositive.isUnit_det {C : Matrix V V ℝ} (hC : StrictlyPositive C) :
    IsUnit C.det := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  simpa [pair, hzero] using hC v hv

/-- The assembled metric is positive on every nonzero tangent vector. -/
theorem positive (base : Matrix H H ℝ) (B : Matrix H V ℝ) (C : Matrix V V ℝ)
    (hb : StrictlyPositive base) (hs : C.IsSymm) (hc : StrictlyPositive C)
    (x : (H → ℝ) × (V → ℝ)) (hx : x ≠ 0) :
    0 < blockForm (upperBlock base B C) B C x x := by
  rw [complete_square base B C hs hc.isUnit_det]
  by_cases h : x.1 = 0
  · have hv : x.2 ≠ 0 := fun hz => hx (Prod.ext h hz)
    simpa [h, correction, pair] using hc x.2 hv
  · apply add_pos_of_pos_of_nonneg (hb x.1 h)
    by_cases h' : x.2 + correction B C x.1 = 0
    · simp [h', pair]
    · exact (hc _ h').le

/-- Every horizontal vector is the displayed lift of its projection. -/
theorem horizontal_iff (base : Matrix H H ℝ) (B : Matrix H V ℝ) (C : Matrix V V ℝ)
    (hs : C.IsSymm) (hc : StrictlyPositive C) (x : (H → ℝ) × (V → ℝ)) :
    (∀ v, blockForm (upperBlock base B C) B C x (0, v) = 0) ↔
      x = horizontalLift B C x.1 := by
  constructor
  · intro hor
    let u := x.2 + correction B C x.1
    have hu := hor u
    rw [complete_square base B C hs hc.isUnit_det] at hu
    have hnull : pair C u u = 0 := by simpa [u, correction, pair] using hu
    have hz : u = 0 := by
      by_contra hn
      exact (hc u hn).ne' hnull
    exact Prod.ext rfl (eq_neg_of_add_eq_zero_left hz)
  · intro he v
    conv_lhs => rw [he]
    exact horizontal_vertical base B C hs hc.isUnit_det x.1 v

/-- Symmetry of the assembled metric follows from symmetry of both diagonal metrics. -/
theorem symmetric (base : Matrix H H ℝ) (B : Matrix H V ℝ) (C : Matrix V V ℝ)
    (hb : base.IsSymm) (hs : C.IsSymm) (hc : IsUnit C.det) (x y : (H → ℝ) × (V → ℝ)) :
    blockForm (upperBlock base B C) B C x y = blockForm (upperBlock base B C) B C y x := by
  rw [complete_square base B C hs hc, complete_square base B C hs hc,
    pair_swap base hb x.1 y.1, pair_swap C hs]

/-- For any prescribed upper left block, the induced form is its Schur complement. -/
theorem induced_form (A : Matrix H H ℝ) (B : Matrix H V ℝ) (C : Matrix V V ℝ)
    (hs : C.IsSymm) (hc : IsUnit C.det) (x y : H → ℝ) :
    blockForm A B C (horizontalLift B C x) (horizontalLift B C y) =
      pair (A - B * C⁻¹ * Bᵀ) x y := by
  simpa [upperBlock] using horizontal_isometry (A - B * C⁻¹ * Bᵀ) B C hs hc x y

section Taylor

/-- Product of two matrix series, at a single coefficient. -/
def coeffMul {I J K : Type*} [Fintype J]
    (A : ℕ → Matrix I J ℝ) (B : ℕ → Matrix J K ℝ) (n : ℕ) : Matrix I K ℝ :=
  ∑ i ∈ Finset.range (n + 1), A i * B (n - i)

/-- Horizontal block obtained by coefficientwise Schur assembly. Here `E`
contains the coefficients of the inverse vertical block. -/
def horizontalCoeff (base : ℕ → Matrix H H ℝ) (D : ℕ → Matrix H V ℝ)
    (E : ℕ → Matrix V V ℝ) (n : ℕ) : Matrix H H ℝ :=
  base n + coeffMul (coeffMul D E) (fun k => (D k)ᵀ) n

/-- The first two coefficient identities in `C E = I` determine the
constant and linear coefficients of the formal inverse. -/
theorem inverse_coefficients (C E : ℕ → Matrix V V ℝ) (hc : IsUnit (C 0).det)
    (h₀ : coeffMul C E 0 = 1) (h₁ : coeffMul C E 1 = 0) :
    E 0 = (C 0)⁻¹ ∧ E 1 = -(C 0)⁻¹ * C 1 * (C 0)⁻¹ := by
  have hzero : C 0 * E 0 = 1 := by simpa [coeffMul] using h₀
  have hone : C 0 * E 1 + C 1 * E 0 = 0 := by
    simpa [coeffMul, Finset.sum_range_succ] using h₁
  have he : E 0 = (C 0)⁻¹ := by
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hc]
      using congrArg ((C 0)⁻¹ * ·) hzero
  refine ⟨he, ?_⟩
  rw [he, add_eq_zero_iff_eq_neg] at hone
  simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hc]
    using congrArg ((C 0)⁻¹ * ·) hone

omit [Fintype H] in
/-- Equations (6)–(8) in the background horizontal–vertical splitting.
The mixed block has zero constant term in this splitting. -/
theorem horizontal_coefficients (base : ℕ → Matrix H H ℝ) (D : ℕ → Matrix H V ℝ)
    (C E : ℕ → Matrix V V ℝ) (hD : D 0 = 0) (hc : IsUnit (C 0).det)
    (h₀ : coeffMul C E 0 = 1) (h₁ : coeffMul C E 1 = 0) :
    horizontalCoeff base D E 1 = base 1 ∧
    horizontalCoeff base D E 2 = base 2 + D 1 * (C 0)⁻¹ * (D 1)ᵀ ∧
    horizontalCoeff base D E 3 = base 3 + D 2 * (C 0)⁻¹ * (D 1)ᵀ +
      D 1 * (C 0)⁻¹ * (D 2)ᵀ - D 1 * (C 0)⁻¹ * C 1 * (C 0)⁻¹ * (D 1)ᵀ := by
  obtain ⟨he₀, he₁⟩ := inverse_coefficients C E hc h₀ h₁
  simp [horizontalCoeff, coeffMul, Finset.sum_range_succ, hD, he₀, he₁, Matrix.add_mul,
    ← Matrix.mul_assoc]
  abel

end Taylor

end Petersen.Schur
