import Petersen.CertificateAxes

/-! # Third-order inputs for the two axis calculations

The vertical inverse background block in the sphere chart is obtained from
the full cometric. Its entries are `3 G₂⁻¹ + Z Zᵀ`, where `Z` is the coordinate
vector of the vertical rotation about the first sphere point. The horizontal
lift and the Schur coefficients below use the background orthogonal splitting.
-/

noncomputable section
namespace Petersen.Certificate.BackgroundJets

open Jet₂

/-- Product splitting coordinates of a base and a vertical vector respectively. -/
def iBase (i : Fin 2) : Fin 4 := i.castLE (by decide)
def iVert (i : Fin 2) : Fin 4 := i.natAdd 2

/-- The inverse of the round metric in a normalized sphere chart, through degree two. -/
def roundInv₂ (d : Vec) (i j : Fin 2) : Jet₂ :=
  let oneij : ℝ := if i=j then 1 else 0
  ⟨oneij,0, (d 2^2+d 3^2)*oneij + d (iVert i)*d (iVert j)⟩

def momenta (c s : ℝ) (d : Vec) (i : Fin 4) : Triple Jet₂ :=
  let a := sphere 1 0 (d 0) (d 1)
  let b := sphere c s (d 2) (d 3)
  let P : Fin 4 → Triple Jet₂ := ![a.p,a.p,b.p,b.p]
  let D : Fin 4 → Triple Jet₂ := ![a.dU,a.dV,b.dU,b.dV]
  cross3 (P i) (D i)

/-- Horizontal lift with prescribed first component, in product coordinates. -/
def liftJet (c s : ℝ) (d : Vec) (i j : Fin 2) : Jet₂ :=
  let P := momenta c s d
  scalar (1/2)*(roundInv₂ d j 0 * dot3 (P 2) (P (iBase i)) +
    roundInv₂ d j 1 * dot3 (P 3) (P (iBase i)))

def verticalInverse (c s : ℝ) (d : Vec) (i j : Fin 2) : Jet₂ :=
  let a := sphere 1 0 (d 0) (d 1)
  let P := momenta c s d
  let Z r := roundInv₂ d r 0 * dot3 (P 2) a.p + roundInv₂ d r 1 * dot3 (P 3) a.p
  scalar 3 * roundInv₂ d i j + Z i*Z j

/-- Contractions with a vertical cometric in the two-dimensional fiber. -/
def verticalPair (C : Fin 2 → Fin 2 → Jet₂) (v w : Fin 2 → Jet₂) :=
  v 0*(C 0 0*w 0+C 0 1*w 1)+v 1*(C 1 0*w 0+C 1 1*w 1)

def liftedRow (L : Fin 2 → Fin 2 → Jet₂) (K : Fin 4 → Fin 4 → Jet₂)
    (i : Fin 2) (j : Fin 4) := K (iBase i) j + L i 0*K 2 j + L i 1*K 3 j

/-- The full second metric coefficient in product coordinates, using eq. (7). -/
def assembledSecond (ax : Axis) (c s : ℝ) (d : Vec) (i j : Fin 4) : Jet₂ :=
  let K := prescribedAxis ax c s d
  let L := liftJet c s d
  let CV := verticalInverse c s d
  let D := liftedRow L (firstTensor ax.channel c s d)
  let K₂ := liftedRow L K
  let P := momenta c s d
  if hi : i.val < 2 then
    if hj : j.val < 2 then
      let a : Fin 2 := ⟨i.val,hi⟩
      let b : Fin 2 := ⟨j.val,hj⟩
      let p := sphere 1 0 (d 0) (d 1)
      let base := scalar (1/64)*(scalar 1 - p.p 2 * p.p 2)*P i 2*P j 2
      K i j + base - (K₂ a j + L b 0*K₂ a 2 + L b 1*K₂ a 3) +
        verticalPair CV (fun n => D a (iVert n)) (fun n => D b (iVert n))
    else K i j
  else K i j

/-- The sole third metric coefficient that enters the principal part of
R₃(02,02); the prescribed perturbation and base both have zero cubic term. -/
def thirdUpper00 (ax : Axis) (c s : ℝ) : Jet₂ :=
  let d := basisDir 2
  let L := liftJet c s d
  let V := verticalInverse c s d
  let H := firstTensor ax.channel c s d
  let D i := liftedRow L H 0 (iVert i)
  let E i := liftedRow L (prescribedAxis ax c s d) 0 (iVert i)
  let u r := V r 0*D 0+V r 1*D 1
  scalar 2*verticalPair V D E - verticalPair (fun i j => H (iVert i) (iVert j)) u u

def gammaSecond (ax : Axis) (c s : ℝ) (i j k : Fin 4) :=
  let K := assembledSecond ax c s
  ((K (basisDir i) j k).linear + (K (basisDir j) i k).linear - (K (basisDir k) i j).linear)/2

def firstInverse (ax : Axis) (c s : ℝ) (i j : Fin 4) : ℝ :=
  -(∑ a, ∑ b, cometric c s i a * (firstTensor ax.channel c s 0 a b).value * cometric c s b j)

/-- The full raw cubic curvature at the unshifted coordinate plane. The six
background Christoffel symbols with two tangential arguments vanish. -/
def thirdRaw (ax : Axis) (c s : ℝ) : ℝ :=
  let G := firstGamma ax.channel c s
  let H := gammaSecond ax c s
  (-(thirdUpper00 ax c s).quadratic) +
    ∑ a, ∑ b, (firstInverse ax c s a b*(G 0 2 a*G 0 2 b-G 0 0 a*G 2 2 b) +
    cometric c s a b*(H 0 2 a*G 0 2 b+G 0 2 a*H 0 2 b-H 0 0 a*G 2 2 b-G 0 0 a*H 2 2 b))

end Petersen.Certificate.BackgroundJets
