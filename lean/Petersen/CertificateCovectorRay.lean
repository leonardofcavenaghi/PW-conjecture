import Petersen.CertificateTensorRay
import Petersen.CertificateCubicJets

/-! # Scalar contractions needed by the pure-axis Schur assembly -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix
open scoped Matrix

def rayPoint (c s : ℝ) (d : Vec) (t : ℝ) : Background.Total :=
  ((sample 1 0 (d 0) (d 1) t).p, (sample c s (d 2) (d 3) t).p)

def rayColumn (c s : ℝ) (d : Vec) (t : ℝ) :=
  coordinateColumns (sample 1 0 (d 0) (d 1) t) (sample c s (d 2) (d 3) t)

def axisPairJet (c s : ℝ) (d : Vec) (v w : Triple Jet₂) :=
  let a := (sphere 1 0 (d 0) (d 1)).p
  let b := (sphere c s (d 2) (d 3)).p
  let k := dot3 a b
  (dot3 v w+axisCorrection (scalar 2) k a b v w * reciprocal (scalar 4-k*k))*scalar (1/3)

def HasVectorJet (f : ℝ → Triple ℝ) (v : Triple Jet₂) := ∀ i, HasJet (fun t => f t i) (v i)

theorem dot3_eq_dotProduct (a b : Triple ℝ) : dot3 a b = a ⬝ᵥ b := by
  simp [dot3, Matrix.vec3_dotProduct, add_assoc]

theorem constantVectorJet (u : Triple ℝ) : HasVectorJet (fun _ => u) (fun n => scalar (u n)) :=
  fun _ => HasJet.const _

theorem firstPointJet (d : Vec) : HasVectorJet (fun t => (sample 1 0 (d 0) (d 1) t).p)
    (sphere 1 0 (d 0) (d 1)).p := fun n => (sample_jets _ _ _ _ n).1

theorem secondPointJet (c s : ℝ) (d : Vec) : HasVectorJet (fun t => (sample c s (d 2) (d 3) t).p)
    (sphere c s (d 2) (d 3)).p := fun n => (sample_jets _ _ _ _ n).1

theorem rayMomentaJet (c s : ℝ) (d : Vec) (i : Fin 4) :
    HasVectorJet (fun t => Background.momentum (rayPoint c s d t) (rayColumn c s d t i))
      (momenta c s d i) := by
  fin_cases i <;> intro n <;> simp [rayPoint,rayColumn,coordinateColumns,Background.momentum]
  · exact HasJet.cross (firstPointJet d) (fun k => (sample_jets 1 0 (d 0) (d 1) k).2.1) n
  · exact HasJet.cross (firstPointJet d) (fun k => (sample_jets 1 0 (d 0) (d 1) k).2.2) n
  · exact HasJet.cross (secondPointJet c s d) (fun k => (sample_jets c s (d 2) (d 3) k).2.1) n
  · exact HasJet.cross (secondPointJet c s d) (fun k => (sample_jets c s (d 2) (d 3) k).2.2) n

theorem axisPairJet_correct {c s : ℝ} (hc : c^2+s^2=1) (d : Vec)
    {v w : ℝ → Triple ℝ} {V W : Triple Jet₂} (hv : HasVectorJet v V) (hw : HasVectorJet w W) :
    HasJet (fun t => w t ⬝ᵥ (Background.axisEquiv (rayPoint c s d t) (t:=1) (by norm_num)).symm (v t))
      (axisPairJet c s d V W) := by
  let a := (sphere 1 0 (d 0) (d 1)).p
  let b := (sphere c s (d 2) (d 3)).p
  let k := dot3 a b
  have ha := firstPointJet d
  have hb := secondPointJet c s d
  have hk := HasJet.dot ha hb
  have hnorm : (scalar 4-k*k).value ≠ 0 := by
    change ((scalar 4).sub (k.mul k)).value ≠ 0
    have hn : 4-c*c ≠ 0 := by nlinarith [sq_nonneg s]
    simpa [k,a,b,dot3,sphere,scalar,Jet₂.sub,Jet₂.mul,
      (show ∀ x y : Jet₂, x+y=x.add y from fun _ _=>rfl),
      (show ∀ x y : Jet₂, x*y=x.mul y from fun _ _=>rfl),Jet₂.add] using hn
  have A := ((HasJet.dot ha hv).mul (HasJet.dot ha hw)).add ((HasJet.dot hb hv).mul (HasJet.dot hb hw))
  have B := ((HasJet.dot ha hv).mul (HasJet.dot hb hw)).add ((HasJet.dot hb hv).mul (HasJet.dot ha hw))
  have D := (((HasJet.const 2).mul A).add (hk.mul B)).mul (((HasJet.const 4).sub (hk.mul hk)).inv hnorm)
  have hj := ((HasJet.dot hv hw).add D).mul (HasJet.const (1/3))
  convert hj using 1
  ext t
  rw [axisInverse_pair _ (sample_unit _ _ _ _ t (by norm_num)) (sample_unit _ _ _ _ t hc)]
  simp only [rayPoint, dot3_eq_dotProduct, sq, div_eq_mul_inv, one_mul, dotProduct_comm (w t) (v t)]
  ring



def killingJet (c s : ℝ) (d : Vec) (w : Triple Jet₂) (i : Fin 4) :=
  axisPairJet c s d (momenta c s d i) w * scalar (1/2)

def verticalCovectorJet (c s : ℝ) (d : Vec) (w : Triple Jet₂) (i : Fin 4) :=
  let b := (sphere c s (d 2) (d 3)).p
  let mom := momenta c s d i
  ((if i.val≥2 then dot3 mom w else scalar 0) -
    axisPairJet c s d mom (fun n => w n-dot3 b w*b n))*scalar (1/2)

def rotationPairJet (c s : ℝ) (d : Vec) (v w : Triple Jet₂) :=
  (dot3 v w-axisPairJet c s d v w)*scalar (1/2)

theorem killingJet_correct {c s : ℝ} (hc : c^2+s^2=1) (d : Vec)
    {w : ℝ → Triple ℝ} {W : Triple Jet₂} (hw : HasVectorJet w W) (i : Fin 4) :
    HasJet (fun t => Background.metric (rayPoint c s d t) (t:=1) (by norm_num)
      (rayColumn c s d t i) (Background.rotation (rayPoint c s d t) (w t))) (killingJet c s d W i) := by
  simp only [metric_rotation]
  simpa only [killingJet,div_eq_mul_inv,one_mul] using
    (axisPairJet_correct hc d (rayMomentaJet c s d i) hw).mul (HasJet.const (1/2))

theorem verticalCovectorJet_correct {c s : ℝ} (hc : c^2+s^2=1) (d : Vec)
    {w : ℝ → Triple ℝ} {W : Triple Jet₂} (hw : HasVectorJet w W) (i : Fin 4) :
    HasJet (fun t => Background.metric (rayPoint c s d t) (t:=1) (by norm_num)
      (rayColumn c s d t i) (0, w t ⨯₃ (rayPoint c s d t).2)) (verticalCovectorJet c s d W i) := by
  let b := (sphere c s (d 2) (d 3)).p
  let P := rayPoint c s d
  let X := rayColumn c s d
  let ur (t : ℝ) := w t-(w t ⬝ᵥ (P t).2) • (P t).2
  let uj := fun n => W n-dot3 b W*b n
  have hb := secondPointJet c s d
  have hu t : (P t).2 ⬝ᵥ (P t).2 = 1 := sample_unit _ _ _ _ t hc
  have hU : HasVectorJet ur uj := by
    intro n
    simp only [ur,← dot3_eq_dotProduct,show ∀ t, dot3 (w t) (P t).2 = dot3 (P t).2 (w t) by
      intro t; simp only [dot3_eq_dotProduct,dotProduct_comm (w t)]]
    exact (hw n).sub ((HasJet.dot hb hw).mul (hb n))
  have hS : HasJet (fun t => ((P t).2 ⨯₃ (X t i).2) ⬝ᵥ w t)
      (if i.val≥2 then dot3 (momenta c s d i) W else scalar 0) := by
    fin_cases i
    · simpa [X,rayColumn,coordinateColumns] using HasJet.const 0
    · simpa [X,rayColumn,coordinateColumns] using HasJet.const 0
    · simpa [Background.momentum, dot3_eq_dotProduct, X,P,rayPoint,rayColumn,coordinateColumns]
        using HasJet.dot (rayMomentaJet c s d 2) hw
    · simpa [Background.momentum, dot3_eq_dotProduct, X,P,rayPoint,rayColumn,coordinateColumns]
        using HasJet.dot (rayMomentaJet c s d 3) hw
  simp only [metric_vertical (rayPoint c s d _) (hu _)]
  simpa only [verticalCovectorJet, P,X,b,ur,uj,div_eq_mul_inv,one_mul] using
    (hS.sub (axisPairJet_correct hc d (rayMomentaJet c s d i) hU)).mul (HasJet.const (1/2))

theorem rotation_metric (P : Background.Total) (v w : Background.Vec) :
    Background.metric P (t:=1) (by norm_num) (Background.rotation P v) (Background.rotation P w) =
      (v ⬝ᵥ w - w ⬝ᵥ (Background.axisEquiv P (t:=1) (by norm_num)).symm v)/2 := by
  let A := Background.axisEquiv P (t:=1) (by norm_num)
  have hm : Background.momentum P (Background.rotation P v) = A v - v := by
    change _ = (1:ℝ)⁻¹ • v+Background.momentum P (Background.rotation P v)-v
    simp
  rw [metric_rotation, hm]
  change w ⬝ᵥ A.symm (A v - v) / 2 = _
  rw [map_sub,LinearEquiv.symm_apply_apply,dotProduct_sub,dotProduct_comm w v]

theorem rotationPairJet_correct {c s : ℝ} (hc : c^2+s^2=1) (d : Vec)
    {v w : ℝ → Triple ℝ} {V W : Triple Jet₂} (hv : HasVectorJet v V) (hw : HasVectorJet w W) :
    HasJet (fun t => Background.metric (rayPoint c s d t) (t:=1) (by norm_num)
      (Background.rotation (rayPoint c s d t) (v t)) (Background.rotation (rayPoint c s d t) (w t)))
      (rotationPairJet c s d V W) := by
  simp only [rotation_metric]
  simpa only [rotationPairJet, div_eq_mul_inv, one_mul,dot3_eq_dotProduct] using
    ((HasJet.dot hv hw).sub (axisPairJet_correct hc d hv hw)).mul (HasJet.const (1/2))

end Petersen.Certificate.BackgroundJets
