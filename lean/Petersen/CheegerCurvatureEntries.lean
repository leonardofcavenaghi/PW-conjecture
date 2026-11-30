import Petersen.CertificateBackground

/-! # Cheeger curvature in the normalized sphere charts at t = 1

The Riemann components are evaluated from the two spatial derivatives of the
background metric. On simple bivectors the resulting quadratic form is a sum
of a round product curvature, a Lie bracket square, and the vertical square
in the horizontal curvature formula.
-/

noncomputable section
namespace Petersen.Certificate.CheegerCurvature
open Petersen.Certificate.BackgroundJets

abbrev Ax := Fin 3 → ℝ
abbrev Ix := Fin 6

def pairs : Ix → Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

/-- Columns of the inverse of the half-cometric in the product-round frame. -/
def flatColumn (c : ℝ) : Fin 4 → Certificate.Vec :=
  ![![2/3,0,-1/3,0],![0,2/(4-c*c),0,-c/(4-c*c)],
    ![-1/3,0,2/3,0],![0,-c/(4-c*c),0,2/(4-c*c)]]

def area (x y : Certificate.Vec) (i j : Fin 4) : ℝ := x i*y j-x j*y i

def axisMomentum (c s : ℝ) (x : Certificate.Vec) : Ax := ![s*x 3,-x 1-c*x 3,x 0+x 2]

structure Forms where
  first : ℝ
  second : ℝ
  lie : Ax
  vertical : Ax

def frameForms (c s : ℝ) (x y : Certificate.Vec) : Forms :=
  let a := area x y 0 1
  let b := area x y 2 3
  let l := cross3 (axisMomentum c s x) (axisMomentum c s y)
  ⟨a,b,l,![2*(a+c*b)+l 0,2*s*b+l 1,l 2]⟩

def columnForms (c s : ℝ) (i : Ix) : Forms :=
  frameForms c s (flatColumn c (pairs i).1) (flatColumn c (pairs i).2)

/-- Pairing with (3I - p₁p₁ᵀ - p₂p₂ᵀ)⁻¹. -/
def verticalPair (c s : ℝ) (u v : Ax) : ℝ :=
  (dot3 u v + axisCorrection 2 c ![1,0,0] ![c,s,0] u v/(4-c*c))/3

def pairing (c s : ℝ) (f g : Forms) :=
  (f.first*g.first + f.second*g.second + dot3 f.lie g.lie/4 +
    3*verticalPair c s f.vertical g.vertical/4)/2

/-- Matrix of wedge product into the standard volume form on bivectors.
Its quadratic contraction vanishes on decomposable bivectors. -/
def wedgeSign (i j : Ix) : ℝ :=
  if (i=0 ∧ j=5) ∨ (i=5 ∧ j=0) ∨ (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) then 1
  else if (i=1 ∧ j=4) ∨ (i=4 ∧ j=1) then -1 else 0

set_option maxHeartbeats 30000000 in
/-- The independent components of the Riemann tensor agree with the proposed
sum of squares up to a multiple of the four-dimensional volume form. This
holds for *all* angles, including the diagonal and the antidiagonal. -/
theorem riemann_entry {c s : ℝ} (h : c^2+s^2=1) (i j : Ix) :
    riemann c s (pairs i).1 (pairs i).2 (pairs j).1 (pairs j).2 =
      pairing c s (columnForms c s i) (columnForms c s j) -
        wedgeSign i j*c/(4-c*c)^2 := by
  generalize hD : 4-c*c = D
  have hDpos : 0 < D := by nlinarith [sq_nonneg s]
  fin_cases i <;> fin_cases j <;>
    simp [pairs, pairing, columnForms, frameForms, flatColumn, axisMomentum,
      area, verticalPair, wedgeSign, riemann, ddMetric, Fin.sum_univ_succ,
      cometric, gamma, dMetric, metricJet, sphere, basisDir, cross3, dot3,
      axisCorrection, scalar, reciprocal,
      (show ∀ v w : Jet₂, v+w = v.add w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v*w = v.mul w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v-w = v.sub w from fun _ _=>rfl),
      Jet₂.add,Jet₂.sub,Jet₂.mul,hD] <;>
    field_simp [hDpos.ne'] <;> grind only

end Petersen.Certificate.CheegerCurvature
