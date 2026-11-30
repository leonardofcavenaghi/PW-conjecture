import Petersen.CertificateWoodbury

/-! # First perturbation of the plane curvature in the normalized chart -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets

open Jet₂

/-- Curvature tensors use the four spatial first variations (12)–(15).
Here the constant axis of each diagonal channel is the torus normal. -/
inductive Channel where
  | A | B | axisX | axisY

def firstTensor (C : Channel) (c s : ℝ) (d : Vec) (i j : Fin 4) : Jet₂ :=
  let a := sphere 1 0 (d 0) (d 1)
  let b := sphere c s (d 2) (d 3)
  let col : Fin 4 → Triple Jet₂ := ![a.dU,a.dV,b.dU,b.dV]
  let p : Fin 4 → Triple Jet₂ := ![a.p,a.p,b.p,b.p]
  let k := dot3 a.p b.p
  let axisPair (v w : Triple Jet₂) :=
    (dot3 v w + axisCorrection (scalar 2) k a.p b.p v w * reciprocal (scalar 4-k*k))*scalar (1/3)
  let momentum (r : Fin 4) := cross3 (p r) (col r)
  let K (w : Triple Jet₂) (r : Fin 4) := axisPair (momentum r) w * scalar (1/2)
  let V (w : Triple Jet₂) (r : Fin 4) :=
    let mom := momentum r
    let second := if r.val ≥ 2 then dot3 mom w else scalar 0
    (second - axisPair mom (fun n => w n - dot3 b.p w * b.p n))*scalar (1/2)
  let ez : Triple Jet₂ := ![scalar 0,scalar 0,scalar 1]
  let sym (u v : Fin 4 → Jet₂) := (u i*v j + u j*v i)*scalar (1/2)
  match C with
  | .A => sym (V a.p) (fun r => scalar (129/20)*K ez r - scalar (69/10)*V ez r)
  | .B => scalar 10*sym (K b.p) (V ez) -
      k*sym (V a.p) (fun r => scalar (9/2)*K ez r - scalar (11/2)*V ez r)
  | .axisX => K ez i * K ez j + sym (K ![scalar 1,scalar 0,scalar 0]) (V ez)
  | .axisY => K ez i * K ez j + sym (K ![scalar 0,scalar 1,scalar 0]) (V ez)

def firstGamma (C : Channel) (c s : ℝ) (i j k : Fin 4) :=
  ((firstTensor C c s (basisDir i) j k).linear + (firstTensor C c s (basisDir j) i k).linear -
    (firstTensor C c s (basisDir k) i j).linear)/2

def firstDD (C : Channel) (c s : ℝ) (i j k l : Fin 4) :=
  (firstTensor C c s (basisDir k+basisDir l) i j).quadratic -
    (firstTensor C c s (basisDir k) i j).quadratic - (firstTensor C c s (basisDir l) i j).quadratic

/-- The first Taylor coefficient of the coordinate curvature formula. `I₁` is
the first coefficient of the inverse metric. -/
def riemannFirst (C : Channel) (c s : ℝ) (I₁ : Fin 4 → Vec) (i j k l : Fin 4) :=
  let G := gamma c s
  let H := firstGamma C c s
  (firstDD C c s i l j k + firstDD C c s j k i l -
    firstDD C c s i k j l - firstDD C c s j l i k)/2 +
  ∑ a, ∑ b, (I₁ a b * (G i l a * G j k b - G i k a * G j l b) +
    cometric c s a b * (H i l a * G j k b + G i l a * H j k b -
      H i k a * G j l b - G i k a * H j l b))

/-- The linear graph term is twice the pairing with the background bivector `02`. -/
def linearGraph (C : Channel) (c s : ℝ) (I₁ : Fin 4 → Vec) : Vec := fun i =>
  2*riemannFirst C c s I₁ 0 2 (graphPairs i).1 (graphPairs i).2

end Petersen.Certificate.BackgroundJets
