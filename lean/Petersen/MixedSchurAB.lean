import Petersen.MixedSchurCD

/-! # The mixed Schur terms containing a variable-axis perturbation -/

noncomputable section
open Matrix
open scoped Matrix
namespace Petersen.GaugeComparison
open Background Perturbation MetricFamily
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

/-- Vertical part of the Killing vector after subtracting its horizontal lift. -/
def verticalK (p : T) (t : ℝ) (z : V₃) : T :=
  (0,z ⨯₃ p.2 - (t/(1+t)) • ((p.1 ⨯₃ (z ⨯₃ p.1)) ⨯₃ p.2))

theorem verticalK_tangent (p : T) (t : ℝ) (z : V₃) : p.2 ⬝ᵥ (verticalK p t z).2 = 0 := by
  simp [verticalK,dotProduct_sub,dotProduct_smul]

theorem verticalK_dual {p : T} {b : V₃} (hq : Equatorial p b) {t : ℝ} (ht : 0<t) (z x : V₃) :
    flat p ht (rotation p z) (0,x) = metric p ht (verticalK p t z) (0,x) := by
  have he : rotation p z = verticalK p t z + lift p t (z ⨯₃ p.1) := by ext1 <;> simp [rotation,verticalK,lift]
  change metric p ht _ _ = _
  rw [he,←Cheeger.ambientForm_apply ht,map_add,ContinuousLinearMap.add_apply,Cheeger.ambientForm_apply ht,Cheeger.ambientForm_apply ht,
    lift_pair p ht hq.first_unit _ (dot_cross_self _ _)]; simp

theorem verticalK_axis {p : T} {b : V₃} (hq : Equatorial p b) {t : ℝ} (ht : 0<t) :
    verticalK p t b = (1+t)⁻¹ • V p b := by
  apply Prod.ext (by simp [verticalK,V]); change b ⨯₃ p.2 - _ • _ = _ • (b ⨯₃ p.2)
  rw [cross_cross_eq_smul_sub_smul',hq.first_unit,one_smul,dotProduct_comm b p.1,hq.first_perp,zero_smul,sub_zero]
  have he : 1-t/(1+t) = (1+t)⁻¹ := by field_simp [show 1+t≠0 by linarith]; ring
  rw [←he,sub_smul,one_smul]

private theorem verticalK_sub (p : T) (t : ℝ) (z b : V₃) :
    verticalK p t (transverseAxis b z) = verticalK p t z - (z ⬝ᵥ b) • verticalK p t b := by
  apply Prod.ext (by simp [verticalK]); change _-_ • _ = _-_
  simp [verticalK,transverseAxis,map_sub,map_smul,smul_sub,smul_smul]; module

theorem schur_c_contraction (p : Petersen.Total) {b : V₃} (hq : Equatorial (Cheeger.ambientPoint p) b)
    {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues) (z : V₃) (U : T) (u : ℝ) (F : Tensor) :
    let P := Cheeger.ambientPoint p
    Schur.pair (verticalBlock ht a f 0 p)⁻¹ (verticalRow p U F)
      (verticalRow p (horizontalAngular P b t u) (cTerm P ht z)) =
      (horizontalScale t u*(z ⬝ᵥ b))*F U (verticalK P t z) := by
  apply schur_row_contraction p ht a f _ _ U _ _ _ (verticalK_tangent (Cheeger.ambientPoint p) t z)
  intro x; rw [(horizontal_rows hq ht z z u _).1,verticalK_dual hq ht]; rfl

/-- One fixed-axis channel at a time. -/
inductive ABChannel | A | B

def ABChannel.tensor : ABChannel → (p : T) → {t : ℝ} → 0<t → V₃ → Tensor
  | .A => tensorAWith
  | .B => tensorBWith

private theorem ABChannel.angular (i : ABChannel) {p : T} {b : V₃} (hq : Equatorial p b) {t : ℝ} (ht : 0<t)
    (e : V₃) (u v u' v' : ℝ) : i.tensor p ht e (Background.angular p b u v) (Background.angular p b u' v') = 0 := by
  cases i <;> simp [ABChannel.tensor,tensorAWith,tensorBWith,sym_apply,V_flat_angular hq ht,rotation_flat_angular hq ht,
    -map_add,-map_sub,add_dotProduct,sub_dotProduct,hq.first_perp,hq.second_perp]

private theorem ABChannel.horizontal (i : ABChannel) {p : T} {b : V₃} (hq : Equatorial p b) {t : ℝ} (ht : 0<t)
    (e : V₃) (u : ℝ) (X : T) : i.tensor p ht e (horizontalAngular p b t u) X =
      (b ⬝ᵥ e)*i.tensor p ht b (horizontalAngular p b t u) X := by
  let v := t/(1+t)*u
  have h := evenTensors_angular hq ht e u v X
  have he := tensors_axis_sub_smul p (Background.angular p b u v) X ht e b (b ⬝ᵥ e)
  rcases i with _ | _
  · exact sub_eq_zero.mp (he.1.symm.trans h.1)
  · exact sub_eq_zero.mp (he.2.symm.trans h.2)

private theorem ABChannel.vertical_axis (i : ABChannel) {p : T} {b : V₃} (hq : Equatorial p b) {t : ℝ} (ht : 0<t) (u : ℝ) :
    i.tensor p ht b (horizontalAngular p b t u) (V p b) = 0 := by
  have h : V p b = Background.angular p b 0 1 := by simp [V,Background.angular]
  rw [h]; exact i.angular hq ht b _ _ _ _

/-- The ac/bc inverse pairing factors through the in-plane part of ez.
Its `b·e` prefactor is bx for the a-channel and by for the b-channel. -/
theorem schur_ab_c (i : ABChannel) (p : Petersen.Total) {b : V₃} (hq : Equatorial (Cheeger.ambientPoint p) b)
    {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues) (e z : V₃) (u v : ℝ) :
    let P := Cheeger.ambientPoint p
    let H := horizontalAngular P b t u
    Schur.pair (verticalBlock ht a f 0 p)⁻¹ (verticalRow p H (i.tensor P ht e))
      (verticalRow p (horizontalAngular P b t v) (cTerm P ht z)) =
      horizontalScale t v*(z ⬝ᵥ b)*(b ⬝ᵥ e)*i.tensor P ht b H (verticalK P t (transverseAxis b z)) := by
  dsimp only
  rw [schur_c_contraction p hq ht,i.horizontal hq ht,verticalK_sub,verticalK_axis hq ht]
  simp only [map_sub,map_smul,smul_eq_mul,i.vertical_axis hq ht,mul_zero,sub_zero]; ring

/-- For ad/bd the Schur contraction carries two horizontal components and
hence cannot enter the first normal derivative. -/
theorem schur_ab_d (i : ABChannel) (p : Petersen.Total) {b : V₃} (hq : Equatorial (Cheeger.ambientPoint p) b)
    {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues) (e w z : V₃) (u v : ℝ) :
    let P := Cheeger.ambientPoint p
    let H := horizontalAngular P b t u
    Schur.pair (verticalBlock ht a f 0 p)⁻¹ (verticalRow p H (i.tensor P ht e))
      (verticalRow p (horizontalAngular P b t v) (dTerm P ht w z)) =
      horizontalScale t v/2*(w ⬝ᵥ b)*(b ⬝ᵥ e)*i.tensor P ht b H (V P z) := by
  dsimp only; rw [schur_d_contraction p hq ht,i.horizontal hq ht]; ring

end Petersen.GaugeComparison
