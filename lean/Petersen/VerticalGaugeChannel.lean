import Petersen.RankOneReduction

/-! # The perpendicular rotation channel with a vertical Killing covector -/

noncomputable section
open Manifold Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background FlatCoordinates Perturbation RotationExpansion
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

def verticalSlope (t : ℝ) : Angle →L[ℝ] ℝ :=
  (1/2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ) -
    (t/(1+2*t)) • ((ContinuousLinearMap.fst ℝ ℝ ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ)))

theorem verticalSlope_apply (t : ℝ) (q : Angle) :
    verticalSlope t q = (q.2-t/(1+2*t)*(q.1+q.2))/2 := by simp [verticalSlope]; ring

def verticalForm (P : T) (b : V₃) {t : ℝ} (ht : 0<t) (x U : E₄) :=
  flat (param P b x) ht (V (param P b x) b) (fderiv ℝ (param P b) x U)

theorem verticalForm_smooth (P : T) (b : V₃) {t : ℝ} (ht : 0<t) (U : E₄) :
    ContDiff ℝ ∞ (fun x => verticalForm P b ht x U) := by
  have hp := param_smooth P b
  have hK := (Cheeger.rotationL.contDiff.comp hp).clm_apply (contDiff_const (c:=b))
  have hV : ContDiff ℝ ∞ (fun x => V (param P b x) b) :=
    contDiff_const.prodMk (contDiff_snd.comp hK)
  have hu := (hp.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c:=U))
  have h := (((contMDiff_iff_contDiff.mp (Cheeger.ambientForm_smooth ht)).comp hp).clm_apply hV).clm_apply hu
  convert h using 1; funext x
  exact (Cheeger.ambientForm_apply ht _ _ _).symm

private theorem vertical_latitude {p : T} {b : V₃} (hb : Equatorial p b) {t : ℝ} (ht : 0<t) (r s : ℝ) :
    flat p ht (V p b) (r • b,s • b) = 0 := by
  have hbb : Reflection.reflect b b = -b := by rw [Reflection.reflect_apply,hb.axis_unit,mul_one]; module
  have hK : Reflection.both b (V p b) = V p b :=
    Prod.ext (by change Reflection.reflect b 0 = 0; simp)
      (by change Reflection.reflect b (b ⨯₃ p.2) = _; simp [Reflection.reflect_apply,V])
  have hV : Reflection.both b (r • b,s • b) = -(r • b,s • b) :=
    Prod.ext (by change Reflection.reflect b (r • b) = -(r • b); simp [hbb])
      (by change Reflection.reflect b (s • b) = -(s • b); simp [hbb])
  exact Reflection.metric_even_odd hb _ _ hK hV ht

theorem verticalForm_on_torus {P : T} {b : V₃} (hb : Equatorial P b) {t : ℝ} (ht : 0<t) {x : E₄}
    (hx : x ∈ fixed reflectCoords) (U : E₄) : verticalForm P b ht x U = verticalSlope t (readAngle U) := by
  obtain ⟨z,v⟩ := x; obtain rfl : v = 0 := (fixed_iff _).1 hx
  obtain ⟨c,d⟩ := U
  unfold verticalForm
  rw [show ((c,d):E₄) = (c,0)+(0,d) by simp,map_add,map_add,angular_differential hb,latitude_differential,
    vertical_latitude (equatorial_param hb z) ht,add_zero,V_flat_angular (equatorial_param hb z) ht,
    (equatorial_param hb z).axis_unit,mul_one,verticalSlope_apply]
  rw [show ((c,0):E₄)+(0,d) = (c,d) by simp]
  rfl

/-- The first coefficient for the d-channel and its chosen quadratic
correction both annihilate a background horizontal angular argument.
In particular the d-channel contributes no Schur quadratic square on
two angular arguments. -/
theorem vertical_channel_horizontal {p : T} {b w : V₃} (hb : Equatorial p b) (hw : w ⬝ᵥ b = 0)
    {t : ℝ} (ht : 0<t) (u : ℝ) (Z : T) :
    let H := angular p b u (t/(1+t)*u)
    let k := flat p ht (rotation p w)
    let v := flat p ht (V p b)
    sym k v H Z = 0 ∧ sym v v H Z = 0 := by
  dsimp only
  have hk := rotation_flat_angular hb ht w u (t/(1+t)*u)
  have hv := V_flat_angular hb ht b u (t/(1+t)*u)
  rw [hw,mul_zero] at hk
  rw [hb.axis_unit,mul_one] at hv
  have he : ((t/(1+t)*u-t/(1+2*t)*(u+t/(1+t)*u))/2) = 0 := by
    field_simp [show 1+t ≠ 0 by linarith,show 1+2*t ≠ 0 by linarith]; ring
  rw [he] at hv
  simp [sym_apply,hk,hv]

/-- At an equatorial angular plane the paper's explicit d² correction
equals the rank-one Gram correction pointwise on the entire torus. -/
theorem vertical_channel_gram {P : T} {b : V₃} (hb : Equatorial P b) (w : V₃) {t : ℝ} (ht : 0<t)
    (q U W : Angle) :
    let p := torusPoint P b q
    let v := flat p ht (V p b)
    metric p ht (rotation p w) (rotation p w) / 4 *
      sym v v (angular p b U.1 U.2) (angular p b W.1 W.2) =
      rankOneGram P b w ht (verticalSlope t) U W q := by
  dsimp only
  have hp : Equatorial (torusPoint P b q) b := equatorial_param hb (angleVector q)
  simp only [rankOneGram,sym_apply,V_flat_angular hp ht,hp.axis_unit,mul_one,verticalSlope_apply]
  ring

end Petersen.GaugeComparison
