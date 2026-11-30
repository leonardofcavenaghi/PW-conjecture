import Petersen.CertificateDiagonal

/-! # Quadratic curvature for the two axis tests of the cubic certificate -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets

open Jet₂

inductive Axis where
  | x | y

def Axis.channel : Axis → Channel
  | .x => .axisX
  | .y => .axisY

/-- The prescribed second tensor k₂,₁ with c=d=1 from Equation (25). -/
def prescribedAxis (axis : Axis) (c s : ℝ) (d : Vec) (i j : Fin 4) : Jet₂ :=
  let a := sphere 1 0 (d 0) (d 1)
  let b := sphere c s (d 2) (d 3)
  let col : Fin 4 → Triple Jet₂ := ![a.dU,a.dV,b.dU,b.dV]
  let p : Fin 4 → Triple Jet₂ := ![a.p,a.p,b.p,b.p]
  let k := dot3 a.p b.p
  let axisPair (v w : Triple Jet₂) :=
    (dot3 v w + axisCorrection (scalar 2) k a.p b.p v w * reciprocal (scalar 4-k*k))*scalar (1/3)
  let momentum (r : Fin 4) := cross3 (p r) (col r)
  let K (w : Triple Jet₂) (r : Fin 4) := axisPair (momentum r) w * scalar (1/2)
  let ez : Triple Jet₂ := ![scalar 0,scalar 0,scalar 1]
  let w : Triple Jet₂ := match axis with
    | .x => ![scalar 1,scalar 0,scalar 0]
    | .y => ![scalar 0,scalar 1,scalar 0]
  let V (r : Fin 4) :=
    let mom := momentum r
    let second := if r.val ≥ 2 then dot3 mom ez else scalar 0
    (second - axisPair mom (fun n => ez n - dot3 b.p ez * b.p n))*scalar (1/2)
  let gK (u v : Triple Jet₂) := (dot3 u v - axisPair u v)*scalar (1/2)
  gK ez ez*K ez i*K ez j + gK w w*scalar (1/4)*V i*V j +
    gK ez w*scalar (1/2)*(K ez i*V j+K ez j*V i)

/-- Upper-block difference between prescribed and assembled second coefficients,
along the only spatial ray on which it enters the raw plane curvature. -/
def axisUpperDifference (axis : Axis) (c s : ℝ) : Jet₂ :=
  let G := metricJet c s (basisDir 2)
  let L := (scalar 0-G 0 2)*reciprocal (G 2 2)
  let K := prescribedAxis axis c s (basisDir 2)
  scalar (1/64) + diagonalCorrection axis.channel c s -
    (K 0 0 + scalar 2 * L * K 0 2 + L * L * K 2 2)

def rawAxis (axis : Axis) (c s : ℝ) :=
  let H := firstGamma axis.channel c s
  let K := prescribedAxis axis c s
  let dd i j k l :=
    (K (basisDir k+basisDir l) i j).quadratic -
    (K (basisDir k) i j).quadratic - (K (basisDir l) i j).quadratic
  (dd 0 2 0 2 - (dd 0 0 2 2 + dd 2 2 0 0)/2) -
    (axisUpperDifference axis c s).quadratic +
    ∑ i, ∑ j, cometric c s i j * (H 0 2 i * H 2 0 j - H 0 0 i * H 2 2 j)

private theorem jet_add (v w : Jet₂) : v+w = v.add w := rfl
private theorem jet_mul (v w : Jet₂) : v*w = v.mul w := rfl
private theorem jet_sub (v w : Jet₂) : v-w = v.sub w := rfl

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 8192 in
theorem axisUpper_quadratic {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    (axisUpperDifference ax c s).quadratic = 0 := by
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  obtain ⟨g02,g22,_,_,g33⟩ := metricEntries h
  simp only [axisUpperDifference, diagonalCorrection, g02, g22, g33]
  cases ax <;> simp [Axis.channel, prescribedAxis, verticalJet, firstTensor, sphere, basisDir,
    cross3, dot3, axisCorrection, scalar, reciprocal, jet_add, jet_mul, jet_sub,
    add, sub, mul, hden] <;> field_simp [h3] <;> grind only [h.sin_sq,h.cos_sq]

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem axisRaw_eq {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    rawAxis ax c s = match ax with
      | .x => (axisX c s z).raw
      | .y => (axisY c z).raw := by
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  simp only [rawAxis, axisUpper_quadratic h, sub_zero]
  cases ax <;> simp [Axis.channel, prescribedAxis, firstTensor, firstGamma, axisX, axisY,
    Fin.sum_univ_succ, cometric, sphere, basisDir, cross3, dot3, axisCorrection,
    scalar, reciprocal, jet_add, jet_mul, jet_sub, add, sub, mul, hden] <;>
    field_simp [h3] <;> grind only [h.sin_sq,h.cos_sq]

end Petersen.Certificate.BackgroundJets
