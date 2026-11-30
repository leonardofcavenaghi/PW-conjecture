import Petersen.Certificate
import Petersen.CertificateChart

/-! # Computing the background curvature entries of Appendix A

At `t=1`, the three-dimensional matrix in the Woodbury formula is
`3I - p₁p₁ᵀ - p₂p₂ᵀ`. Its inverse has a scalar denominator
`4 - ⟨p₁,p₂⟩²`. We compute the spatial metric jets along coordinate
lines using the normalized-chart jets of Appendix A.1. -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets

open Jet₂

instance : Add Jet₂ := ⟨Jet₂.add⟩
instance : Sub Jet₂ := ⟨Jet₂.sub⟩
instance : Mul Jet₂ := ⟨Jet₂.mul⟩

def scalar (x : ℝ) : Jet₂ := ⟨x,0,0⟩

/-- Quadratic Taylor expansion of the reciprocal at a nonzero constant term. -/
def reciprocal (x : Jet₂) : Jet₂ :=
  ⟨1/x.value, -x.linear/x.value^2, x.linear^2/x.value^3 - x.quadratic/x.value^2⟩

theorem mul_reciprocal (x : Jet₂) (h : x.value ≠ 0) :
    x * reciprocal x = scalar 1 := by
  change Jet₂.mul _ _ = _
  simp [Jet₂.mul, reciprocal, scalar, h]
  field_simp
  constructor <;> ring

abbrev Triple (A : Type*) := Fin 3 → A

def dot3 {A : Type*} [Mul A] [Add A] (v w : Triple A) :=
  v 0*w 0 + v 1*w 1 + v 2*w 2

def cross3 {A : Type*} [Mul A] [Sub A] (v w : Triple A) : Triple A :=
  ![v 1*w 2-v 2*w 1, v 2*w 0-v 0*w 2, v 0*w 1-v 1*w 0]

/-- A compressed expression for contraction with the inverse axis matrix.
The numerator is interpreted over either the real numbers or their spatial jets. -/
def axisCorrection {A : Type*} [Mul A] [Add A] (two k : A) (a b v w : Triple A) :=
  two * (dot3 a v*dot3 a w + dot3 b v*dot3 b w) +
    k * (dot3 a v*dot3 b w + dot3 b v*dot3 a w)

/-- Contract the closed inverse with the original axis operator to obtain the
identity. Here `av,bv` are the contractions of `v` with the unit axes and
`aw,bw` are the analogous contractions of an arbitrary test vector. -/
theorem axis_inverse_contraction (k av bv aw bw vw : ℝ) (hk : 4-k^2 ≠ 0) :
    ((3*vw-av*aw-bv*bw) +
      (2*((2*av-k*bv)*aw + (2*bv-k*av)*bw) +
        k*((2*av-k*bv)*bw + (2*bv-k*av)*aw))/(4-k^2))/3 = vw := by
  field_simp
  ring

/-- Data for one sphere in a direction with chart speeds `u,v`. -/
structure SphereJet where
  p : Triple Jet₂
  dU : Triple Jet₂
  dV : Triple Jet₂

def sphere (c s u v : ℝ) : SphereJet :=
  let p : Triple ℝ := ![c,s,0]
  let a : Triple ℝ := ![-s,c,0]
  let b : Triple ℝ := ![0,0,1]
  let Q := u^2+v^2
  let m i := u*a i+v*b i
  ⟨fun i => ⟨p i,m i,-Q*p i/2⟩,
   fun i => ⟨a i,-u*p i,-Q*a i/2-u*m i⟩,
   fun i => ⟨b i,-v*p i,-Q*b i/2-v*m i⟩⟩

/-- The assembled chart vectors use precisely the jets of the sphere
coordinate functions and of their derivatives before truncation. -/
theorem sphere_position (c s u v : ℝ) (i : Fin 3) :
    (sphere c s u v).p i =
      ofSmooth (chartRay (![c,s,0] i) (![-s,c,0] i) (![0,0,1] i) u v) := by
  rw [chartRay_jet]; rfl

theorem sphere_dU (c s u v : ℝ) (i : Fin 3) :
    (sphere c s u v).dU i =
      ofSmooth (columnRay (![c,s,0] i) (![-s,c,0] i) (![0,0,1] i) u v) := by
  rw [columnRay_jet]; rfl

theorem sphere_dV (c s u v : ℝ) (i : Fin 3) :
    (sphere c s u v).dV i =
      ofSmooth (columnRay (![c,s,0] i) (![0,0,1] i) (![-s,c,0] i) v u) := by
  rw [columnRay_jet]
  simp [sphere, add_comm]

/-- Input coordinates `(u₁,v₁,u₂,v₂)`, with the first point at longitude zero. -/
def metricJet (c s : ℝ) (d : Vec) (i j : Fin 4) : Jet₂ :=
  let a := sphere 1 0 (d 0) (d 1)
  let b := sphere c s (d 2) (d 3)
  let col : Fin 4 → Triple Jet₂ := ![a.dU,a.dV,b.dU,b.dV]
  let p : Fin 4 → Triple Jet₂ := ![a.p,a.p,b.p,b.p]
  let v := cross3 (p i) (col i)
  let w := cross3 (p j) (col j)
  let k := dot3 a.p b.p
  let G := if i.val / 2 = j.val / 2 then dot3 (col i) (col j) else scalar 0
  let corr := axisCorrection (scalar 2) k a.p b.p v w
  (G - (dot3 v w + corr*reciprocal (scalar 4-k*k))*scalar (1/3)) * scalar (1/2)

/-- Coordinate direction in the four-dimensional chart. -/
def basisDir (i j : Fin 4) : ℝ := if j = i then 1 else 0

def dMetric (c s : ℝ) (i j k : Fin 4) : ℝ :=
  (metricJet c s (basisDir k) i j).linear

/-- The polarized homogeneous quadratic coefficient is the mixed second derivative. -/
def ddMetric (c s : ℝ) (i j k l : Fin 4) : ℝ :=
  (metricJet c s (basisDir k + basisDir l) i j).quadratic -
  (metricJet c s (basisDir k) i j).quadratic - (metricJet c s (basisDir l) i j).quadratic

def gamma (c s : ℝ) (i j k : Fin 4) : ℝ :=
  (dMetric c s j k i + dMetric c s i k j - dMetric c s i j k)/2

/-- Equation (2) for the inverse background metric. The coordinate tangent
frame at the center is orthonormal for the product round metric. -/
def cometric (c s : ℝ) (i j : Fin 4) : ℝ :=
  let axes : Fin 4 → Triple ℝ := ![![0,0,1],![0,-1,0],![0,0,1],![s,-c,0]]
  2*((if i=j then 1 else 0)+dot3 (axes i) (axes j))

/-- The complete background Riemann component calculated from spatial jets. -/
def riemann (c s : ℝ) (i j k l : Fin 4) : ℝ :=
  (ddMetric c s i l j k + ddMetric c s j k i l -
    ddMetric c s i k j l - ddMetric c s j l i k)/2 +
  ∑ a, ∑ b, cometric c s a b *
    (gamma c s i l a * gamma c s j k b - gamma c s i k a * gamma c s j l b)

/-- The six ordered bivectors used for the plane graph are `02`, the four
linear coordinates below, and the determinant term in the `13` direction. -/
def graphPairs : Fin 4 → Fin 4 × Fin 4 := ![(1,2),(3,2),(0,1),(0,3)]

def graphMatrix (c s : ℝ) (i j : Fin 4) : ℝ :=
  let L := graphPairs
  let r := riemann c s (L i).1 (L i).2 (L j).1 (L j).2
  let e := riemann c s 0 2 1 3
  if (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) then r+e
  else if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then r-e else r

set_option maxHeartbeats 12000000 in
/-- Computing the background Riemann components from the spatial metric jets
and including the quadratic wedge correction gives the full matrix used by
the reduction certificate at every generic angle. -/
theorem graphMatrix_eq {c s z : ℝ} (h : GenericAngle c s z) :
    graphMatrix c s = background c z := by
  have hz := h.pos
  have h3 : z+3 ≠ 0 := by positivity
  have hden : 4-c*c = z+3 := by nlinarith [h.cos_sq]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [graphMatrix, graphPairs, background, symmetricMatrix, riemann, ddMetric,
      Fin.sum_univ_succ, cometric, gamma, dMetric, metricJet, sphere, basisDir,
      cross3, dot3, axisCorrection, scalar, reciprocal,
      (show ∀ v w : Jet₂, v+w = v.add w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v*w = v.mul w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v-w = v.sub w from fun _ _=>rfl), add, sub, mul, hden] <;>
    field_simp [h3] <;>
    grind only [h.sin_sq, h.cos_sq]

end Petersen.Certificate.BackgroundJets
