import Petersen.VerticalGaugeReduction

/-! # The mixed cd Gram correction on every angular torus -/

noncomputable section
open Matrix
open scoped Matrix ContDiff
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background Perturbation
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

def transverseAxis (b w : V₃) := w - (w ⬝ᵥ b) • b

theorem transverseAxis_perp {b : V₃} (h : b ⬝ᵥ b = 1) (w : V₃) : transverseAxis b w ⬝ᵥ b = 0 := by
  simp [transverseAxis,sub_dotProduct,smul_dotProduct,h]

theorem rotation_axis_pair {p : T} {b : V₃} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) (w z : V₃) :
    metric p ht (rotation p z) (rotation p w) =
      metric p ht (rotation p (transverseAxis b z)) (rotation p (transverseAxis b w)) +
        (z ⬝ᵥ b)*(w ⬝ᵥ b)/(1+2*t) := by
  have hK : rotation p b = angular p b 1 1 := by simp [rotation,angular]
  have hb (v : V₃) : metric p ht (rotation p v) (rotation p b) = (v ⬝ᵥ b)/(1+2*t) := by
    rw [hK]
    change flat p ht (rotation p v) _ = _
    rw [rotation_flat_angular hp ht]
    field_simp [show 1+2*t ≠ 0 by linarith]; ring
  have hL (v : V₃) : metric p ht (rotation p b) (rotation p v) = (v ⬝ᵥ b)/(1+2*t) :=
    (metric_symmetric _ _ _ _).trans (hb v)
  simp only [←Cheeger.ambientForm_apply ht] at hL hb ⊢
  simp only [transverseAxis,map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,hL,hb,hp.axis_unit]
  ring

/-- Angular values of the explicit cd correction minus the odd--odd Gram
product. This discrepancy is constant in both longitudes. The statement
allows arbitrary fixed axes z,w and specializes to ez,ex. -/
theorem mixed_gram_difference {p : T} {b : V₃} (hp : Equatorial p b) {t : ℝ} (ht : 0<t)
    (z w : V₃) (U W : Angle) :
    let A := angular p b U.1 U.2
    let B := angular p b W.1 W.2
    let K := fun a => flat p ht (rotation p a)
    let v := fun a => flat p ht (V p a)
    metric p ht (rotation p z) (rotation p w) * sym (K z) (v z) A B -
      (z ⬝ᵥ b)^2 * metric p ht (rotation p (transverseAxis b z)) (rotation p (transverseAxis b w)) *
        sym (K b) (v b) A B =
      (z ⬝ᵥ b)^3*(w ⬝ᵥ b)/(1+2*t) *
        (((U.1+U.2)/(2*(1+2*t)) * verticalSlope t W +
          verticalSlope t U * ((W.1+W.2)/(2*(1+2*t))))/2) := by
  dsimp only
  rw [rotation_axis_pair hp ht w z]
  simp only [sym_apply,rotation_flat_angular hp ht,V_flat_angular hp ht,hp.axis_unit,mul_one,verticalSlope_apply]
  ring

end Petersen.GaugeComparison
