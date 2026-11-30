import Petersen.VerticalGaugeAssembly

/-! # The mixed and vertical angular entries of the pure c family -/

noncomputable section
open Manifold Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background FlatCoordinates Perturbation MetricFamily
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

def pureC (c : ℝ) : Amplitudes := ⟨0,0,c,0⟩

def cShift (t c s : ℝ) : ℝ := (s*c+s^2*c^2/(1+2*t))/(4*(1+2*t)^2)

def cMixed (t c s : ℝ) := -t/(2*(1+2*t)) + cShift t c s

def cVertical (t c s : ℝ) := (1-t/(1+2*t))/2 + cShift t c s

private theorem angular_versus_vertical {P : T} {b : V₃} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (u v : ℝ) (z : V₃) : metric P ht (angular P b u v) (0,z) =
      ((v-t/(1+2*t)*(u+v))/2)*((b ⨯₃ P.2) ⬝ᵥ z) := by
  rw [metric_woodbury,angular_momentum hp,axis_inverse_angular hp ht]
  have htr : (P.2 ⨯₃ z) ⬝ᵥ b = (b ⨯₃ P.2) ⬝ᵥ z :=
    (dotProduct_comm _ _).trans ((triple_product_permutation _ _ _).trans ((triple_product_permutation _ _ _).trans (dotProduct_comm _ _)))
  change (((u • (b ⨯₃ P.1)) ⬝ᵥ (0:V₃) + (v • (b ⨯₃ P.2)) ⬝ᵥ z) -
    ((P.1 ⨯₃ (0:V₃)) + (P.2 ⨯₃ z)) ⬝ᵥ ((t/(1+2*t)*(u+v)) • b))/2 = _
  simp [smul_dotProduct,dotProduct_smul,htr]; ring

theorem pureC_mixed_vertical {t : ℝ} (ht : 0<t) (c : ℝ) (f : Petersen.Total → CorrectionValues) (s : ℝ)
    (hf : SmoothCorrections f) (hz : ∀ p, (f p).chi = 0) (hpos : FamilyPositive ht (pureC c) f s) (p : Petersen.Total)
    (hp : Equatorial (Cheeger.ambientPoint p) ez) (u v : ℝ) (X : E₄)
    (hX : Cheeger.ambientD p X = angular (Cheeger.ambientPoint p) ez u v) (Z : E₂) :
    (smoothTotal ht (pureC c) f s hf hpos).inner p X (0,Z) =
      (cMixed t c s*u+cVertical t c s*v)*((ez ⨯₃ Cheeger.point p.2) ⬝ᵥ (Cheeger.sphereDifferential p.2 Z)) := by
  let P := Cheeger.ambientPoint p
  let z := Cheeger.sphereDifferential p.2 Z
  have hD : Cheeger.ambientD p (0,Z) = (0,z) := Prod.ext (Cheeger.sphereDifferential p.1).map_zero rfl
  have he : rotation P ez = angular P ez 1 1 := by simp [angular,rotation]
  have hKU : flat P ht (rotation P ez) (angular P ez u v) = (u+v)/(2*(1+2*t)) := by
    rw [rotation_flat_angular hp ht,hp.axis_unit,mul_one]
  have hKZ : flat P ht (rotation P ez) (0,z) =
      ((1-t/(1+2*t)*(1+1))/2)*((ez ⨯₃ P.2) ⬝ᵥ z) := by
    rw [he]; exact angular_versus_vertical hp ht 1 1 z
  have hKK : metric P ht (rotation P ez) (rotation P ez) = 1/(1+2*t) := by
    rw [he]; exact (frame_gram hp ht).1
  rw [vertical_agree,givenForm_spec,prescribed,Cheeger.totalPair,hX,hD]
  change metric P ht (angular P ez u v) (0,z) + s*first P ht (pureC c) (angular P ez u v) (0,z) +
    s^2*second P ht (pureC c) (f p) (angular P ez u v) (0,z)+s^3*third P ht (f p) (angular P ez u v) (0,z)=_
  rw [angular_versus_vertical (P:=P) hp ht u v z]
  simp [first,second,third,pureC,hz p,sym_apply,hKU,hKZ,hKK,cMixed,cVertical,cShift]
  change _ = _*((ez ⨯₃ P.2) ⬝ᵥ z)
  field_simp [show 1+2*t ≠ 0 by linarith]; ring

theorem angular_base_value {p b : V₃} (hb : b = ez) (hp : p ⬝ᵥ p = 1) (hpz : p ⬝ᵥ b = 0)
    (t c s : ℝ) : base p t c s (b ⨯₃ p) (b ⨯₃ p) =
      1/(2*(1+t))+(s*c+s^2*c^2/(2*(1+t)))*(1/(2*(1+t)))^2 := by
  subst b
  have hunit : ez ⬝ᵥ ez = 1 := by rw [Matrix.vec3_dotProduct]; change (0:ℝ)*0+0*0+1*1=1; norm_num
  have hcross : (ez ⨯₃ p) ⬝ᵥ (ez ⨯₃ p) = 1 := by
    rw [cross_dot_cross,hp,hunit,hpz,dotProduct_comm ez,hpz]; norm_num
  simp only [base,baseRound,hcross]; ring

end Petersen.GaugeComparison
