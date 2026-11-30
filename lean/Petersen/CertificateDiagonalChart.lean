import Petersen.CertificateRiemannRay
import Petersen.CertificateMeans

/-! # The two normalized diagonal tests in the appendix -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix MetricFamily RayDerivatives
open scoped Matrix ContDiff

inductive DiagonalAxis where | A | B

def DiagonalAxis.channel : DiagonalAxis → Channel
  | .A => .A
  | .B => .B

def diagonalLinear (a : DiagonalAxis) (c s : ℝ) (d : Vec) (t : ℝ) : TensorEntries :=
  fun i j=>realFirstRay a.channel c s d i j t

/-- The exact coordinate metric for the normalized A or B test. Both use the
fixed axis ez in place of the original axis, leave the base fixed, and take
the prescribed quadratic and cubic tensors to be zero. -/
def normalizedDiagMetric (a : DiagonalAxis) (c s : ℝ) (d : Vec) (t q : ℝ) (i j : Fin 4) : ℝ :=
  let G := rayInitial c s d t
  let H := diagonalLinear a c s d t
  if hi : i.val<2 then
    if hj : j.val<2 then
      let B := mixedEntries G+q • mixedEntries H
      let C := verticalEntries G+q • verticalEntries H
      Schur.upperBlock (baseConstant c s d t) B C ⟨i.val,hi⟩ ⟨j.val,hj⟩
    else G i j+q*H i j
  else G i j+q*H i j

theorem diagonalLinear_symmetric (a : DiagonalAxis) (c s : ℝ) (d : Vec) (t : ℝ) (i j : Fin 4) :
    diagonalLinear a c s d t i j=diagonalLinear a c s d t j i := by
  cases a <;> simp only [diagonalLinear,realFirstRay,DiagonalAxis.channel,firstContraction] <;> ring

theorem normalizedDiagMetric_zero (a : DiagonalAxis) (c s : ℝ) (d : Vec) (t : ℝ) (i j : Fin 4) :
    normalizedDiagMetric a c s d t 0 i j=chartSchurMetric .x c s d t 0 i j := by
  simp [normalizedDiagMetric,chartSchurMetric,blockPolynomial_zero]

def diagonalDisplacement (a : DiagonalAxis) (c s z : ℝ) := match a with
  | .A => channelA c s z
  | .B => channelB c s z

/-- The upper-block perturbation has no base input of its own. Its first
coefficient comes from the mixed and vertical prescribed blocks. -/
def diagonal_upper_coeff (a : DiagonalAxis) {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ)
    (hn : IsUnit (rayVerticalBlock c s d t).det) :=
  upper_polynomial_coefficients (baseConstant c s d t) 0 0 (rayMixedBlock c s d t)
    (mixedEntries (diagonalLinear a c s d t)) 0 (rayVerticalBlock c s d t)
    (verticalEntries (diagonalLinear a c s d t)) 0 hn (by
      intro q
      apply Matrix.IsSymm.ext
      intro i j
      simp only [blockPolynomial,smul_zero,add_zero,Matrix.add_apply,Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul,
        verticalEntries,Matrix.of_apply]
      rw [diagonalLinear_symmetric a c s d t (iVert j) (iVert i)]
      exact congrArg (fun v=>v+q*diagonalLinear a c s d t (iVert i) (iVert j))
        (rayInitial_symmetric hc d t (iVert j) (iVert i)))

end Petersen.Certificate.BackgroundJets
