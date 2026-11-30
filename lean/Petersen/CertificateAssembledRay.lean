import Petersen.CertificateSchurFrame
import Petersen.CertificateSecondTensorRay

/-! # Spatial Taylor jets of the quadratic and cubic Schur contractions -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix

/-- The prescribed base coefficient at order two on coordinate columns. -/
def rayBaseTwo (c s : ℝ) (d : Vec) (i j : Fin 4) (t : ℝ) :=
  let p := rayPoint c s d t
  let X := rayColumn c s d t
  (1/64)*(1-p.1 2*p.1 2)*Background.momentum p (X i) 2*Background.momentum p (X j) 2

def realLiftRow (L : RealBlock) (K : Fin 4 → Fin 4 → ℝ) (i : Fin 2) (j : Fin 4) :=
  K (iBase i) j+L i 0*K 2 j+L i 1*K 3 j

def realVerticalPair (C : RealBlock) (v w : Fin 2 → ℝ) :=
  v 0*(C 0 0*w 0+C 0 1*w 1)+v 1*(C 1 0*w 0+C 1 1*w 1)

/-- Quadratic metric coefficient recovered in the original product coordinates
from equation (7) in the true background horizontal–vertical frame. -/
def rayAssembledTwo (ax : Axis) (c s : ℝ) (d : Vec) (i j : Fin 4) (t : ℝ) :=
  let H a b := realFirstRay ax.channel c s d a b t
  let K a b := raySecond ax c s d a b t
  let L := rayShift c s d t
  let V := (rayVerticalBlock c s d t)⁻¹
  let D := realLiftRow L H
  let E := realLiftRow L K
  if hi : i.val<2 then
    if hj : j.val<2 then
      let a : Fin 2 := ⟨i.val,hi⟩
      let b : Fin 2 := ⟨j.val,hj⟩
      K i j + rayBaseTwo c s d i j t - (E a j+L b 0*E a 2+L b 1*E a 3) +
        realVerticalPair V (fun n=>D a (iVert n)) (fun n=>D b (iVert n))
    else K i j
  else K i j

/-- The order-three uncorrected pure-axis component (00), from equation (8). -/
def rayAssembledThree00 (ax : Axis) (c s : ℝ) (t : ℝ) :=
  let d := basisDir 2
  let H a b := realFirstRay ax.channel c s d a b t
  let K a b := raySecond ax c s d a b t
  let L := rayShift c s d t
  let V := (rayVerticalBlock c s d t)⁻¹
  let D i := realLiftRow L H 0 (iVert i)
  let E i := realLiftRow L K 0 (iVert i)
  let u i := V i 0*D 0+V i 1*D 1
  2*realVerticalPair V D E - realVerticalPair (Matrix.of fun i j => H (iVert i) (iVert j)) u u

theorem liftRow_correct {L : ℝ → RealBlock} {K : ℝ → Fin 4 → Fin 4 → ℝ}
    {l : JetBlock} {k : Fin 4 → Fin 4 → Jet₂} (hL : HasBlockJet L l)
    (hK : ∀ i j, HasJet (fun t=>K t i j) (k i j)) (i : Fin 2) (j : Fin 4) :
    HasJet (fun t=>realLiftRow (L t) (K t) i j) (liftedRow l k i j) :=
  ((hK _ _).add ((hL _ _).mul (hK _ _))).add ((hL _ _).mul (hK _ _))

theorem verticalPair_correct {V : ℝ → RealBlock} {X Y : ℝ → Fin 2 → ℝ}
    {v : JetBlock} {x y : Fin 2 → Jet₂} (hv : HasBlockJet V v)
    (hx : ∀ i, HasJet (fun t=>X t i) (x i)) (hy : ∀ i, HasJet (fun t=>Y t i) (y i)) :
    HasJet (fun t=>realVerticalPair (V t) (X t) (Y t)) (verticalPair v x y) :=
  ((hx 0).mul (((hv 0 0).mul (hy 0)).add ((hv 0 1).mul (hy 1)))).add
    ((hx 1).mul (((hv 1 0).mul (hy 0)).add ((hv 1 1).mul (hy 1))))

theorem assembledSecond_correct {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (d : Vec) (i j : Fin 4) :
    HasJet (rayAssembledTwo ax c s d i j) (assembledSecond ax c s d i j) := by
  have hc : c^2+s^2=1 := by linarith [h.cos_sq,h.sin_sq]
  obtain ⟨hV,hL⟩ := chartSchurFrame_correct h d
  have hK := prescribedAxis_correct hc ax d
  have hH := firstTensor_correct hc ax.channel d
  have hD := liftRow_correct hL hH
  have hE := liftRow_correct hL hK
  have hP := firstPointJet d 2
  have hM := rayMomentaJet c s d
  have hbase := ((((HasJet.const (1/64)).mul ((HasJet.const 1).sub (hP.mul hP))).mul
    (hM i 2)).mul (hM j 2))
  unfold rayAssembledTwo assembledSecond
  by_cases hi : i.val<2 <;> by_cases hj : j.val<2 <;> simp only [hi,hj,↓reduceDIte]
  · exact (((hK i j).add hbase).sub (((hE _ j).add ((hL _ 0).mul (hE _ 2))).add
      ((hL _ 1).mul (hE _ 3)))).add (verticalPair_correct hV (fun n=>hD _ (iVert n)) (fun n=>hD _ (iVert n)))
  all_goals exact hK i j

theorem thirdUpper00_correct {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    HasJet (rayAssembledThree00 ax c s) (thirdUpper00 ax c s) := by
  let d := basisDir 2
  have hc : c^2+s^2=1 := by linarith [h.cos_sq,h.sin_sq]
  obtain ⟨hV,hL⟩ := chartSchurFrame_correct h d
  have hK := prescribedAxis_correct hc ax d
  have hH := firstTensor_correct hc ax.channel d
  have hD (n) := liftRow_correct hL hH 0 (iVert n)
  have hE (n) := liftRow_correct hL hK 0 (iVert n)
  have hu (i) := ((hV i 0).mul (hD 0)).add ((hV i 1).mul (hD 1))
  exact ((HasJet.const 2).mul (verticalPair_correct hV hD hE)).sub
    (verticalPair_correct (fun i j=>hH (iVert i) (iVert j)) hu hu)

end Petersen.Certificate.BackgroundJets
