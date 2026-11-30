import Petersen.Coefficients
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Plane-variation data for Appendix A

The input formulas below are the intermediate coordinate curvature entries
from `pw_exact_certificate.py`, expressed in `s = sin δ`, `c = cos δ` and
`z = s²`. The four graph coordinates use the ordered pairs (12,32,01,03).
The subsequent theorems verify stationarity and reduction from these entries.
Their identification with the Riemann tensor of the proposed metric is a
separate calculation. -/

noncomputable section
namespace Petersen.Certificate
open Petersen.Coefficients

abbrev Vec := Fin 4 → ℝ

private theorem entry0 {α} (a b c d : α) : ![a,b,c,d] (0 : Fin 4) = a := rfl
private theorem entry1 {α} (a b c d : α) : ![a,b,c,d] (1 : Fin 4) = b := rfl
private theorem entry2 {α} (a b c d : α) : ![a,b,c,d] (2 : Fin 4) = c := rfl
private theorem entry3 {α} (a b c d : α) : ![a,b,c,d] (3 : Fin 4) = d := rfl

/-- A centrosymmetric, symmetric matrix with the indicated first two rows. -/
def symmetricMatrix (a b c d e f : ℝ) : Fin 4 → Vec :=
  ![![a,b,c,d], ![b,e,f,c], ![c,f,e,b], ![d,c,b,a]]

/-- Matrix of the quadratic term of the background plane variation,
including the correction from the second-order wedge term. -/
def background (c z : ℝ) : Fin 4 → Vec :=
  symmetricMatrix
    ((31*z^2 - 249*z + 270)/(36*(z + 3)^3))
    (-c*(z^2 - 159*z + 810)/(72*(z + 3)^3))
    ((2*z^2 - 291*z + 405)/(36*(z + 3)^3))
    (c*(z^2 + 255*z - 540)/(72*(z + 3)^3))
    ((z^2 - 213*z + 648)/(36*(z + 3)^3))
    (c*(z^2 + 39*z - 1188)/(72*(z + 3)^3))

/-- Inputs for the linear and quadratic variations of the curvature numerator. -/
structure PlaneVariation where
  linearTerm : Vec
  displacement : Vec
  raw : ℝ

/-- The four entries of the Euclidean dot product are the four graph directions. -/
def dot (v w : Vec) : ℝ := v 0*w 0 + v 1*w 1 + v 2*w 2 + v 3*w 3

/-- The linear system for the first optimizing displacement. -/
def Stationary (M : Fin 4 → Vec) (p : PlaneVariation) : Prop :=
  ∀ i, 2 * dot (M i) p.displacement + p.linearTerm i = 0

/-- Four times the reduced raw coefficient at a stationary displacement. -/
def second (p : PlaneVariation) : ℝ := 4*p.raw + 2*dot p.linearTerm p.displacement

def channelA (c s z : ℝ) : PlaneVariation where
  linearTerm := ![-c*s*(49*z^2 - 2298*z + 9945)/(960*(z + 3)^3),
      s*(49*z^2 - 1914*z + 5337)/(320*(z + 3)^3),
      c*s*(67*z^2 + 450*z - 16533)/(960*(z + 3)^3),
      -s*(67*z^2 + 2834*z - 3621)/(320*(z + 3)^3)]
  displacement := ![-3*c*s*(z^2 - 355*z + 1020)/(320*z*(z + 15)),
      -s*(737*z + 2295)/(320*(z + 15)),
      -3*c*s*(z - 715)/(320*(z + 15)),
      s*(49*z^2 + 5787*z - 3060)/(320*z*(z + 15))]
  raw := (4802*z^3 - 88919*z^2 + 398991*z - 39006)/(25600*(z + 3)^3)

def channelB (c s z : ℝ) : PlaneVariation where
  linearTerm := ![-s*(18*z^3 + 13*z^2 - 534*z + 1359)/(144*(z + 3)^3),
      -c*s*(65*z^2 - 24*z - 3249)/(288*(z + 3)^3),
      -s*(27*z^3 + 446*z^2 + 1029*z + 2394)/(144*(z + 3)^3),
      c*s*(173*z^2 + 228*z + 1719)/(288*(z + 3)^3)]
  displacement := ![s*(15*z^3 - 1523*z^2 - 3462*z + 3330)/(96*z*(z + 15)),
      -c*s*(219*z + 155)/(32*(z + 15)),
      s*(15*z^2 - 2003*z + 4140)/(96*(z + 15)),
      -c*s*(33*z^2 - 1457*z - 1110)/(32*z*(z + 15))]
  raw := -(984*z^4 + 6392*z^3 + 19575*z^2 - 10314*z - 10557)/(576*(z + 3)^3)

def axisX (c s z : ℝ) : PlaneVariation where
  linearTerm := ![c*s*(z^2 + 117*z - 90)/(144*(z + 3)^3),
      s*(z^2 - 123*z + 54)/(72*(z + 3)^3),
      -c*s*(z^2 - 93*z + 144)/(144*(z + 3)^3),
      s*(20*z^2 - 69*z + 45)/(72*(z + 3)^3)]
  displacement := ![0,
      s/12,
      0,
      -s/6]
  raw := z*(13*z^2 - 5*z + 12)/(576*(z + 3)^3)

def axisY (c z : ℝ) : PlaneVariation where
  linearTerm := ![(z^3 + 134*z^2 + 15*z - 270)/(144*(z + 3)^3),
      -c*(z^2 - 91*z - 138)/(48*(z + 3)^3),
      -(z^3 - 94*z^2 + 147*z + 450)/(144*(z + 3)^3),
      -c*(13*z^2 - 39*z - 90)/(48*(z + 3)^3)]
  displacement := ![-1/12,
      -c/12,
      1/6,
      c/6]
  raw := -(12*z^3 + 3*z^2 - 79*z - 84)/(576*(z + 3)^3)

/-- First-order curvature paired on the linear graph bivectors. -/
def firstOnGraph (c z : ℝ) : Fin 4 → Vec :=
  symmetricMatrix
    ((29*z - 45)/(108*(z + 3)^2))
    (-c*(z - 9)/(108*(z + 3)^2))
    (-(7*z + 9)/(54*(z + 3)^2))
    (c*(z + 9)/(108*(z + 3)^2))
    (-(z - 81)/(108*(z + 3)^2))
    (c*(z - 27)/(108*(z + 3)^2))

/-- Cubic coefficient of the graph curvature after the optimizing substitution.
The entries `R₀(13,Lᵢ)` are zero in both axis cases. -/
def third (p : PlaneVariation) (r3 : ℝ) (r2 : Vec) (r1 : Fin 4 → Vec)
    (r1Mixed : ℝ) : ℝ :=
  let w := p.displacement
  4 * (r3 + 2 * dot r2 w + dot w (fun i => dot (r1 i) w) +
    2 * (w 0*w 3 - w 1*w 2)*r1Mixed)

def axisXThird (c s z : ℝ) : ℝ :=
  third (axisX c s z) (-(5*z^2 + 45*z - 54)/(3456*(z + 3)^2))
    ![-c*s*(5*z + 27)/(1728*(z + 3)^2),
      -s*(9*z - 29)/(576*(z + 3)^2),
      c*s*(2*z + 9)/(432*(z + 3)^2),
      s*(9*z - 29)/(576*(z + 3)^2)]
    (firstOnGraph c z) (c/(3*(z + 3)^2))

def axisYThird (c z : ℝ) : ℝ :=
  third (axisY c z) (-z*(z - 13)/(3456*(z + 3)^2))
    ![-(5*z^2 + 9*z - 42)/(1728*(z + 3)^2),
      c*(8*z + 3)/(432*(z + 3)^2),
      (5*z^2 + 15*z - 24)/(1728*(z + 3)^2),
      -c*(19*z + 15)/(864*(z + 3)^2)]
    (firstOnGraph c z) (c/(3*(z + 3)^2))

/-- `z>0` excludes precisely the exceptional angles of the fixed-base-point slices. -/
structure GenericAngle (c s z : ℝ) : Prop where
  sin_sq : s^2 = z
  cos_sq : c^2 = 1-z
  pos : 0 < z

theorem channelA_stationary {c s z : ℝ} (h : GenericAngle c s z) :
    Stationary (background c z) (channelA c s z) := by
  have h3 : z+3 ≠ 0 := by linarith [h.pos]
  have h15 : z+15 ≠ 0 := by linarith [h.pos]
  intro i
  fin_cases i <;> dsimp [dot, background, symmetricMatrix, channelA] <;>
    field_simp [h.pos.ne', h3, h15] <;> ring_nf <;>
    simp only [h.cos_sq] <;> ring

theorem channelA_second {c s z : ℝ} (h : GenericAngle c s z) :
    second (channelA c s z) = faa z := by
  have h3 : z+3 ≠ 0 := by linarith [h.pos]
  have h15 : z+15 ≠ 0 := by linarith [h.pos]
  dsimp [second, dot, channelA, faa]
  field_simp [h.pos.ne', h3, h15]
  ring_nf
  simp only [h.cos_sq, h.sin_sq]
  ring

theorem channelB_stationary {c s z : ℝ} (h : GenericAngle c s z) :
    Stationary (background c z) (channelB c s z) := by
  have h3 : z+3 ≠ 0 := by linarith [h.pos]
  have h15 : z+15 ≠ 0 := by linarith [h.pos]
  intro i
  fin_cases i <;> dsimp [dot, background, symmetricMatrix, channelB] <;>
    field_simp [h.pos.ne', h3, h15] <;> ring_nf <;>
    simp only [h.cos_sq] <;> ring

theorem channelB_second {c s z : ℝ} (h : GenericAngle c s z) :
    second (channelB c s z) = fbb z := by
  have h3 : z+3 ≠ 0 := by linarith [h.pos]
  have h15 : z+15 ≠ 0 := by linarith [h.pos]
  dsimp [second, dot, channelB, fbb]
  field_simp [h.pos.ne', h3, h15]
  ring_nf
  simp only [h.cos_sq, h.sin_sq]
  ring

theorem axisX_stationary {c s z : ℝ} (h : GenericAngle c s z) :
    Stationary (background c z) (axisX c s z) := by
  have h3 : z+3 ≠ 0 := by linarith [h.pos]
  intro i
  fin_cases i <;> dsimp [dot, background, symmetricMatrix, axisX] <;>
    field_simp [h3] <;> ring

theorem axisX_second {c s z : ℝ} (h : GenericAngle c s z) :
    second (axisX c s z) = 0 := by
  have h3 : z+3 ≠ 0 := by linarith [h.pos]
  dsimp [second, dot, axisX]
  field_simp [h3]
  ring_nf
  simp only [h.sin_sq]
  ring

theorem axisX_third {c s z : ℝ} (h : GenericAngle c s z) :
    axisXThird c s z = 1/144 := by
  have h3 : z+3 ≠ 0 := by linarith [h.pos]
  simp only [axisXThird, third, dot, axisX, firstOnGraph, symmetricMatrix,
    entry0, entry1, entry2, entry3, zero_mul, mul_zero, add_zero, zero_add]
  field_simp [h3]
  ring_nf
  simp only [h.sin_sq]
  ring

theorem axisY_stationary {c s z : ℝ} (h : GenericAngle c s z) :
    Stationary (background c z) (axisY c z) := by
  have h3 : z+3 ≠ 0 := by linarith [h.pos]
  intro i
  fin_cases i <;> dsimp [dot, background, symmetricMatrix, axisY] <;>
    field_simp [h3] <;> ring_nf <;>
    simp only [h.cos_sq] <;> ring

theorem axisY_second {c s z : ℝ} (h : GenericAngle c s z) :
    second (axisY c z) = 0 := by
  have h3 : z+3 ≠ 0 := by linarith [h.pos]
  dsimp [second, dot, axisY]
  field_simp [h3]
  ring_nf
  simp only [h.cos_sq]
  ring

theorem axisY_third {c s z : ℝ} (h : GenericAngle c s z) :
    axisYThird c z = 1/144 := by
  have h3 : z+3 ≠ 0 := by linarith [h.pos]
  simp only [axisYThird, third, dot, axisY, firstOnGraph, symmetricMatrix,
    entry0, entry1, entry2, entry3]
  field_simp [h3]
  ring_nf
  simp only [h.cos_sq]
  ring


/-- A positive leading pivot and positive determinant give a strictly positive
binary quadratic form at every nonzero vector. -/
private theorem binary_positive {a b d x y : ℝ} (ha : 0 < a) (hdet : 0 < a*d-b^2)
    (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < a*x^2+2*b*x*y+d*y^2 := by
  have h : 0 < (a*x+b*y)^2 + (a*d-b^2)*y^2 := by
    by_cases hy : y = 0
    · subst y
      simpa using sq_pos_of_ne_zero (mul_ne_zero ha.ne' (hxy.resolve_right (by simp)))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hy))
  exact pos_of_mul_pos_right (a := a) (by nlinarith only [h]) ha.le

private theorem pos_pair {u v : ℝ} (hs : 0 < u+v) (hp : 0 < u*v) : 0 < u ∧ 0 < v := by
  rcases mul_pos_iff.mp hp with h | h
  · exact h
  · linarith [h.1, h.2]

/-- Positivity of the background graph Hessian at every generic angle. The
centrosymmetric matrix splits into two binary quadratic forms under reversal
of the four graph coordinates. -/
theorem background_positive {c s z : ℝ} (h : GenericAngle c s z) (v : Vec) (hv : v ≠ 0) :
    0 < dot v (fun i => dot (background c z i) v) := by
  have hzpos := h.pos
  let M := background c z
  let a := M 0 0
  let b := M 0 1
  let u := M 0 2
  let d := M 0 3
  let e := M 1 1
  let f := M 1 2
  let Dp := (a+d)*(e+f)-(b+u)^2
  let Dm := (a-d)*(e-f)-(b-u)^2
  have h3 : z+3 ≠ 0 := by linarith [h.pos]
  have hle : z ≤ 1 := by linarith [sq_nonneg c, h.cos_sq]
  have ha : 0 < a := by
    dsimp [a, M, background, symmetricMatrix]
    apply div_pos _ (by positivity)
    nlinarith [sq_nonneg z]
  have haProd : (a+d)*(a-d) =
      z*(z^3+4350*(1-z)^2+5370-2667*z)/(5184*(z+3)^5) := by
    dsimp [a, d, M, background, symmetricMatrix]
    field_simp [h3]
    ring_nf
    rw [h.cos_sq]
    ring
  obtain ⟨ap, am⟩ : 0 < a+d ∧ 0 < a-d := by
    apply pos_pair (by linarith)
    rw [haProd]
    apply div_pos (mul_pos h.pos _) (by positivity)
    nlinarith [sq_nonneg (1-z), pow_pos h.pos 3]
  have hdSum : Dp+Dm = 2*(15-7*z)/(72*(z+3)^3) := by
    dsimp [Dp, Dm, a, b, u, d, e, f, M, background, symmetricMatrix]
    field_simp [h3]
    ring_nf
    rw [h.cos_sq]
    ring
  have hdProd : Dp*Dm = z*(z+15)/(5184*(z+3)^5) := by
    dsimp [Dp, Dm, a, b, u, d, e, f, M, background, symmetricMatrix]
    field_simp [h3]
    ring_nf
    have h4 : c^4 = (1-z)^2 := by rw [← h.cos_sq]; ring
    rw [h4, h.cos_sq]
    ring
  obtain ⟨dp, dm⟩ : 0 < Dp ∧ 0 < Dm := by
    apply pos_pair
    · rw [hdSum]
      apply div_pos _ (by positivity)
      linarith
    · rw [hdProd]
      exact div_pos (mul_pos h.pos (by linarith [h.pos])) (by positivity)
  let P := (a+d)*(v 0+v 3)^2 + 2*(b+u)*(v 0+v 3)*(v 1+v 2) + (e+f)*(v 1+v 2)^2
  let N := (a-d)*(v 0-v 3)^2 + 2*(b-u)*(v 0-v 3)*(v 1-v 2) + (e-f)*(v 1-v 2)^2
  have splitForm : 2*dot v (fun i => dot (background c z i) v) = P+N := by
    simp only [P, N, a, d, b, u, e, f, M, dot, background, symmetricMatrix, entry0, entry1, entry2, entry3]
    ring
  have posSum : 0 < P+N := by
    by_cases hp : v 0 + v 3 ≠ 0 ∨ v 1 + v 2 ≠ 0
    · have ppos : 0 < P := binary_positive ap dp hp
      by_cases hn : v 0-v 3 ≠ 0 ∨ v 1-v 2 ≠ 0
      · exact add_pos ppos (binary_positive am dm hn)
      · push Not at hn
        simpa [N, hn.1, hn.2] using ppos
    · push Not at hp
      have hne : v 0-v 3 ≠ 0 ∨ v 1-v 2 ≠ 0 := by
        by_contra! hz
        apply hv
        funext i
        fin_cases i
        · change v 0 = 0; linarith [hp.1, hz.1]
        · change v 1 = 0; linarith [hp.2, hz.2]
        · change v 2 = 0; linarith [hp.2, hz.2]
        · change v 3 = 0; linarith [hp.1, hz.1]
      have npos : 0 < N := binary_positive am dm hne
      simpa [P, hp.1, hp.2] using npos
  linarith only [splitForm, posSum]

/-- Quadratic coefficient at an arbitrary first-order displacement. -/
def objective (M : Fin 4 → Vec) (p : PlaneVariation) (v : Vec) : ℝ :=
  4 * (p.raw + dot p.linearTerm v + dot v (fun i => dot (M i) v))

private theorem complete_square (a b u d e f : ℝ) (p : PlaneVariation) (v : Vec)
    (h : Stationary (symmetricMatrix a b u d e f) p) :
    objective (symmetricMatrix a b u d e f) p v = second p +
      4*dot (v - p.displacement) (fun i => dot (symmetricMatrix a b u d e f i) (v-p.displacement)) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [objective, second, dot, symmetricMatrix, entry0, entry1, entry2, entry3,
    Pi.sub_apply] at h0 h1 h2 h3 ⊢
  linear_combination (4*v 0-2*p.displacement 0)*h0 + (4*v 1-2*p.displacement 1)*h1 +
    (4*v 2-2*p.displacement 2)*h2 + (4*v 3-2*p.displacement 3)*h3

/-- The reduced value is attained and is strictly smaller than the value at
every other first-order displacement. -/
theorem stationary_minimum {c s z : ℝ} (h : GenericAngle c s z) {p : PlaneVariation}
    (hs : Stationary (background c z) p) :
    objective (background c z) p p.displacement = second p ∧
    ∀ v ≠ p.displacement, second p < objective (background c z) p v := by
  have completed (v : Vec) : objective (background c z) p v = second p +
      4*dot (v-p.displacement) (fun i => dot (background c z i) (v-p.displacement)) :=
    complete_square _ _ _ _ _ _ p v hs
  constructor
  · rw [completed, sub_self]
    simp [dot]
  · intro v hv
    rw [completed]
    linarith only [background_positive h (v-p.displacement) (sub_ne_zero.mpr hv)]

end Petersen.Certificate
