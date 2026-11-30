import Petersen.Torus
import Mathlib.LinearAlgebra.BilinearMap

/-! # Prescribed tensors of the perturbation

All tensors in this file act on ambient Cartesian vectors and restrict to the
sphere tangent planes. The scalar correction functions enter through their
values at the point. Sections 5, 7 and 8 impose differential equations on them.
-/

noncomputable section
namespace Petersen.Perturbation

open Petersen.Background Matrix
open scoped Matrix

abbrev Covector := Module.Dual ℝ Background.Total
abbrev Tensor := LinearMap.BilinForm ℝ Background.Total

/-- Symmetrized tensor product of one-forms, with the factor 1/2. -/
def sym (a b : Covector) : Tensor :=
  (1/2 : ℝ) • (a.smulRight b + b.smulRight a)

theorem sym_apply (a b : Covector) (X Y : Background.Total) :
    sym a b X Y = (a X * b Y + b X * a Y) / 2 := by
  simp [sym, LinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem sym_swap (a b : Covector) (X Y : Background.Total) : sym a b X Y = sym a b Y X := by
  simp only [sym_apply]
  ring

/-- Musical isomorphism for the background metric, in Cartesian coordinates. -/
def flat (p : Background.Total) {t : ℝ} (ht : 0 < t) (W : Background.Total) : Covector where
  toFun := metric p ht W
  map_add' X Y := by simp [metric, round, dotProduct_add]; ring
  map_smul' c X := by simp [metric, round, dotProduct_smul]; ring

def J (p : Background.Total) (w : Vec) : Background.Total := (w ⨯₃ p.1, -(w ⨯₃ p.2))
def V (p : Background.Total) (w : Vec) : Background.Total := (0, w ⨯₃ p.2)
abbrev ex : Vec := ![1, 0, 0]
abbrev ey : Vec := ![0, 1, 0]
abbrev ez : Vec := ![0, 0, 1]

structure Amplitudes where
  A : ℝ
  B : ℝ
  c : ℝ
  d : ℝ

/-- Values of the extended Fourier corrections at a point. -/
structure CorrectionValues where
  faa : ℝ
  fbb : ℝ
  fab : ℝ
  ad : ℝ
  bd : ℝ
  chi : ℝ

def tensorA (p : Background.Total) {t : ℝ} (ht : 0 < t) : Tensor :=
  sym (flat p ht (V p (p.1 + p.2)))
      (3 • flat p ht (rotation p ex) + (69/20 : ℝ) • flat p ht (J p ex))

def tensorB (p : Background.Total) {t : ℝ} (ht : 0 < t) : Tensor :=
  let K := fun w => flat p ht (rotation p w)
  let V' := fun w => flat p ht (V p w)
  5 • sym (K (p.1 + p.2) + K (p.2 - p.1)) (V' ey) -
    (p.1 ⬝ᵥ p.2) • sym (V' (p.1 + p.2))
      ((7/4 : ℝ) • K ey + (11/4 : ℝ) • flat p ht (J p ey))

def first (p : Background.Total) {t : ℝ} (ht : 0 < t) (a : Amplitudes) : Tensor :=
  let K := fun w => flat p ht (rotation p w)
  a.A • tensorA p ht + a.B • tensorB p ht + a.c • sym (K ez) (K ez) +
    a.d • sym (K ex) (flat p ht (V p ez))

def second (p : Background.Total) {t : ℝ} (ht : 0 < t) (a : Amplitudes)
    (f : CorrectionValues) : Tensor :=
  let K := fun w => flat p ht (rotation p w)
  let V' := fun w => flat p ht (V p w)
  let gKK := fun w v => metric p ht (rotation p w) (rotation p v)
  let ab := (a.A^2 * f.faa) • sym (V' ex) (V' ex) +
    (a.B^2 * f.fbb) • sym (V' ey) (V' ey) +
    (2*a.A*a.B*f.fab) • sym (V' ex) (V' ey)
  let cd := (a.c^2 * gKK ez ez) • sym (K ez) (K ez) +
    (a.d^2 / 4 * gKK ex ex) • sym (V' ez) (V' ez) +
    (a.c*a.d * gKK ez ex) • sym (K ez) (V' ez)
  let mixed := (2*a.A*a.d*f.ad) • sym (V' ex) (V' ez) +
    (2*a.B*a.d*f.bd) • sym (V' ey) (V' ez)
  ab + cd + mixed

def third (p : Background.Total) {t : ℝ} (ht : 0 < t) (f : CorrectionValues) : Tensor :=
  let v := flat p ht (V p ez)
  f.chi • sym v v

theorem first_swap (p : Background.Total) {t : ℝ} (ht : 0 < t) (a : Amplitudes)
    (X Y : Background.Total) : first p ht a X Y = first p ht a Y X := by
  simp [first, tensorA, tensorB, sym_swap]

theorem second_swap (p : Background.Total) {t : ℝ} (ht : 0 < t) (a : Amplitudes)
    (f : CorrectionValues) (X Y : Background.Total) : second p ht a f X Y = second p ht a f Y X := by
  simp [second, sym_swap]

theorem third_swap (p : Background.Total) {t : ℝ} (ht : 0 < t) (f : CorrectionValues)
    (X Y : Background.Total) : third p ht f X Y = third p ht f Y X := by simp [third, sym_swap]

def baseRound (t : ℝ) (X Y : Vec) := (X ⬝ᵥ Y) / (2*(1+t))

/-- Equation (15), including the quadratic base correction. -/
def base (p : Vec) (t c s : ℝ) (X Y : Vec) : ℝ :=
  let W := ez ⨯₃ p
  let β := baseRound t W
  baseRound t X Y + (s*c + s^2*c^2*β W) * β X * β Y

/-- Completing a square gives a uniform lower bound for the full base polynomial. -/
theorem base_lower (p : Vec) {t : ℝ} (ht : 0 < t) (c s : ℝ) (X : Vec) :
    3 / 4 * baseRound t X X ≤ base p t c s X X := by
  let W := ez ⨯₃ p
  let a := s * c * baseRound t W X
  let Y := (1/2 : ℝ) • X + a • W
  have hYY : 0 ≤ baseRound t Y Y := div_nonneg
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (Y i)) (by linarith)
  suffices base p t c s X X = 3/4 * baseRound t X X + baseRound t Y Y by linarith
  simp only [base, baseRound, Y, W, a, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm X (ez ⨯₃ p)]
  ring

private theorem vertical_flat_lift {p : Background.Total} {t : ℝ} (ht : 0 < t)
    (hp : p.1 ⬝ᵥ p.1 = 1) (w x : Vec) (hx : p.1 ⬝ᵥ x = 0) :
    flat p ht (V p w) (lift p t x) = 0 := by
  change metric p ht (V p w) (lift p t x) = 0
  rw [metric_symmetric, lift_pair p ht hp x hx]
  simp [V]

private theorem axis_flat_lift {p : Background.Total} {t : ℝ} (ht : 0 < t)
    (hp : p.1 ⬝ᵥ p.1 = 1) (w x : Vec) (hx : p.1 ⬝ᵥ x = 0) :
    flat p ht (rotation p w) (lift p t x) = baseRound t (w ⨯₃ p.1) x := by
  change metric p ht (rotation p w) (lift p t x) = _
  rw [metric_symmetric, lift_pair p ht hp x hx]
  simp [baseRound, rotation, dotProduct_comm x]

/-- Only the projected Killing-field square contributes on two horizontal
lifts, so the first prescribed tensor meets the linear submersion condition. -/
theorem first_horizontal {p : Background.Total} {t : ℝ} (ht : 0 < t)
    (hp : p.1 ⬝ᵥ p.1 = 1) (a : Amplitudes) (x y : Vec)
    (hx : p.1 ⬝ᵥ x = 0) (hy : p.1 ⬝ᵥ y = 0) :
    first p ht a (lift p t x) (lift p t y) =
      a.c * baseRound t (ez ⨯₃ p.1) x * baseRound t (ez ⨯₃ p.1) y := by
  simp [first, tensorA, tensorB, sym_apply, vertical_flat_lift ht hp _ _ hx,
    vertical_flat_lift ht hp _ _ hy, axis_flat_lift ht hp _ _ hx, axis_flat_lift ht hp _ _ hy]
  ring

theorem third_horizontal {p : Background.Total} {t : ℝ} (ht : 0 < t)
    (hp : p.1 ⬝ᵥ p.1 = 1) (f : CorrectionValues) (x y : Vec)
    (hx : p.1 ⬝ᵥ x = 0) (hy : p.1 ⬝ᵥ y = 0) :
    third p ht f (lift p t x) (lift p t y) = 0 := by
  simp [third, sym_apply, vertical_flat_lift ht hp _ _ hx, vertical_flat_lift ht hp _ _ hy]

end Petersen.Perturbation
