import Petersen.CertificateMatrixRay
import Petersen.CertificateVerticalJets

/-! # Background mixed and vertical blocks of the real normalized chart -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix

def rayVerticalBlock (c s : ℝ) (d : Vec) (t : ℝ) : RealBlock :=
  Matrix.of fun i j => realMetricRay c s d (iVert i) (iVert j) t

def rayMixedBlock (c s : ℝ) (d : Vec) (t : ℝ) : RealBlock :=
  Matrix.of fun i j => realMetricRay c s d (iBase i) (iVert j) t

def rayShift (c s : ℝ) (d : Vec) (t : ℝ) : RealBlock :=
  -(rayMixedBlock c s d t * (rayVerticalBlock c s d t)⁻¹)

/-- The spatial inverse cometric and horizontal shift used throughout the
cubic certificate are the Taylor jets of the actual background blocks. -/
theorem chartSchurFrame_correct {c s z : ℝ} (h : GenericAngle c s z) (d : Vec) :
    HasBlockJet (fun t => (rayVerticalBlock c s d t)⁻¹) (verticalInverse c s d) ∧
    HasBlockJet (rayShift c s d) (liftJet c s d) := by
  let C : JetBlock := fun i j => metricJet c s d (iVert i) (iVert j)
  let B : JetBlock := fun i j => metricJet c s d (iBase i) (iVert j)
  have hden : 4-c*c ≠ 0 := by nlinarith [h.cos_sq, h.pos]
  have hC : HasBlockJet (rayVerticalBlock c s d) C :=
    fun i j => metricJet_correct hden d (iVert i) (iVert j)
  have hB : HasBlockJet (rayMixedBlock c s d) B :=
    fun i j => metricJet_correct hden d (iBase i) (iVert j)
  have hprod : jetProd (verticalInverse c s d) C = jetId := by
    funext i j
    exact verticalProduct_eq h d i j
  refine ⟨(hC.inverse_and_right hprod).1,hC.shift hB hprod ?_⟩
  intro i j
  have ha (x y z : Jet₂) : x+(y+z)=(x+y)+z := by
    change Jet₂.add x (Jet₂.add y z) = Jet₂.add (Jet₂.add x y) z
    simp [Jet₂.add,add_assoc]
  rw [ha]
  exact liftedMixed_eq h d i j

end Petersen.Certificate.BackgroundJets
