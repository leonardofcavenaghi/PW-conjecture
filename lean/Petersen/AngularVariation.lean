import Petersen.FlatTensors
import Petersen.TorusFourierCoefficients
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The curvature correction operator on the flat torus (Lemma 3.1) -/

noncomputable section
namespace Petersen.AngularVariation

open scoped ContDiff Matrix
open Background Perturbation

abbrev Angle := ℝ × ℝ
def X : Angle := (1, 1)
def Y : Angle := (-1, 1)

def operator (xx yy xy : Angle → ℝ) (p : Angle) : ℝ :=
  iteratedFDeriv ℝ 2 xy p ![X,Y] -
    (iteratedFDeriv ℝ 2 yy p ![X,X] + iteratedFDeriv ℝ 2 xx p ![Y,Y]) / 2

/-- The three entries of the tensor `V_w♭ ⊙ V_v♭` in the parallel frame. -/
theorem vertical_entries {p : Background.Total} {b : Vec} (hb : Equatorial p b) {t : ℝ}
    (ht : 0 < t) (w v : Vec) :
    let h := sym (flat p ht (V p w)) (flat p ht (V p v))
    let a := (w ⬝ᵥ b) * (v ⬝ᵥ b)
    let q := 1+2*t
    h (frameX p b) (frameX p b) = a/(4*q^2) ∧
    h (frameY p b) (frameY p b) = a/4 ∧
    h (frameX p b) (frameY p b) = a/(4*q) := by
  obtain ⟨hwx,hwy⟩ := vertical_frame hb ht w
  obtain ⟨hvx,hvy⟩ := vertical_frame hb ht v
  dsimp only
  simp only [sym_apply, flat, V, LinearMap.coe_mk, AddHom.coe_mk, hwx, hwy, hvx, hvy]
  constructor
  · field_simp [show 1 + 2*t ≠ 0 by linarith]; ring
  · constructor <;> field_simp [show 1 + 2*t ≠ 0 by linarith] <;> ring

/-- Substituting those entries gives exactly the angular Fourier operator
from Section 7, with the two normal-axis factors. -/
theorem vertical_operator {t : ℝ} (ht : 0 < t) (a : ℝ) (f : Angle → ℝ)
    (hf : ContDiff ℝ 2 f) (p : Angle) :
    operator ((a/(4*(1+2*t)^2)) • f) ((a/4) • f) ((a/(4*(1+2*t))) • f) p =
      a * Fourier.realCorrection t f p := by
  let q := 1+2*t
  let H := fderiv ℝ (fderiv ℝ f) p
  have hxy : H Y X = H X Y := hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _
  have hd : ((1+t,t) : Angle) = (q/2) • X - (1/2 : ℝ) • Y := by
    ext <;> simp [q, X, Y] <;> ring
  simp only [operator, iteratedFDeriv_const_smul_apply hf.contDiffAt,
    ContinuousMultilinearMap.smul_apply, smul_eq_mul, Fourier.realCorrection, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change _ * H X Y - (_ * H X X + _ * H Y Y) / 2 = _ * (_ * H (1+t,t) (1+t,t))
  rw [hd]
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hxy, q]
  field_simp [show 1+2*t ≠ 0 by linarith]
  ring

/-- On functions of the relative angle the horizontal half-field
`(1+t,t)` differentiates with speed `-1`. -/
theorem relative_angle (t : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (p : Angle) :
    Fourier.realCorrection t (fun x => f (x.2-x.1)) p =
      -(2*(1+2*t)^2)⁻¹ * iteratedDeriv 2 f (p.2-p.1) := by
  let δ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have he : (fun x : Angle => f (x.2-x.1)) = f ∘ δ := rfl
  rw [Fourier.realCorrection, he, δ.iteratedFDeriv_comp_right hf p (by simp)]
  simp [δ, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]

end Petersen.AngularVariation
