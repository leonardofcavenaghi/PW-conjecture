import Petersen.OddAngularFields
import Petersen.AngularSchurMixed

/-! # The actual mixed quadratic coefficients vanish on their axis hypersurfaces -/

noncomputable section
open Matrix Filter Topology
open scoped Matrix ContDiff
namespace Petersen.GaugeComparison
open AngularChart AngularVariation FlatCoordinates Background Perturbation MetricFamily
local notation "T" => Background.Total

private theorem ab_horizontal_zero {Q : T} {b : Vec} (hp : Equatorial Q b) {t : ℝ} (ht : 0<t)
    {A B : ℝ} (hA : A*(b ⬝ᵥ ex)=0) (hB : B*(b ⬝ᵥ ey)=0) (u : ℝ) (Z : T) :
    abFirst Q ht A B (horizontalAngular Q b t u) Z=0 := by
  let H:=horizontalAngular Q b t u
  have ha := (tensors_axis_sub_smul Q H Z ht ex b (b ⬝ᵥ ex)).1
  have hb := (tensors_axis_sub_smul Q H Z ht ey b (b ⬝ᵥ ey)).2
  have ha' := (evenTensors_angular hp ht ex u (t/(1+t)*u) Z).1
  have hb' := (evenTensors_angular hp ht ey u (t/(1+t)*u) Z).2
  have eA : tensorA Q ht H Z=(b ⬝ᵥ ex)*tensorAWith Q ht b H Z := sub_eq_zero.mp (ha.symm.trans ha')
  have eB : tensorB Q ht H Z=(b ⬝ᵥ ey)*tensorBWith Q ht b H Z := sub_eq_zero.mp (hb.symm.trans hb')
  change A*(tensorA Q ht H Z)+B*(tensorB Q ht H Z)=0
  rw [eA,eB,←mul_assoc,←mul_assoc,hA,hB]; simp

private theorem abD_angular_zero {Q : T} {b : Vec} (hp : Equatorial Q b) {t : ℝ} (ht : 0<t)
    {A B : ℝ} (hA : A*(b ⬝ᵥ ex)=0) (hB : B*(b ⬝ᵥ ey)=0) (d : ℝ) (f : CorrectionValues) (U W : Angle) :
    abDSecond Q ht A B d f (angular Q b U.1 U.2) (angular Q b W.1 W.2)=0 := by
  rcases mul_eq_zero.mp hA with ha | ha <;> rcases mul_eq_zero.mp hB with hb | hb <;>
    simp [abDSecond,sym_apply,V_flat_angular hp ht,dotProduct_comm ex b,dotProduct_comm ey b,ha,hb]

/-- The mixed metric entry on every longitude vanishes as soon as the two
weighted fixed axes have no projection onto the torus normal. Scalar
correction fields are allowed at all three orders. -/
theorem mixed_ab_cd_zero_tensor {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    {A B : ℝ} (hA : A*(b ⬝ᵥ ex)=0) (hB : B*(b ⬝ᵥ ey)=0) (c d : ℝ)
    (f : Petersen.Total → CorrectionValues) (hf : SmoothCorrections f) (U W : Angle) :
    secondAngular hp ht ⟨A,B,c,d⟩ f U W=secondAngular hp ht ⟨-A,-B,c,d⟩ f U W := by
  funext q
  let Q:=torusPoint P b q
  let p:=sphereParam hp (angleInclude q)
  let H:=horizontalAngular Q b t
  let F:=abFirst Q ht A B
  have hq : Equatorial Q b := equatorial_param hp (angleVector q)
  have hz (u : ℝ) : verticalRow p (H u) F=0 := by
    funext i; exact ab_horizontal_zero hq ht hA hB u _
  have hs := mixed_ab_cd_second hp ht A B c d f hf U W q
  dsimp only at hs
  rw [abD_angular_zero hq ht hA hB] at hs
  have hm (C : Block) : mixedGram p C F (cdFirst Q ht c d) (H U.1) (H W.1)=0 := by
    simp only [mixedGram,hz,Schur.pair,zero_dotProduct,add_zero]
  rw [hm,zero_add] at hs
  linarith

/-- Genuine geometric vanishing of all four AB-by-cd polarized coefficients
on their zero-axis hypersurfaces. The two graph infima may be represented
by independent smooth coordinate fields. -/
theorem mixed_ab_cd_zero {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (hgen : (P.1 ⬝ᵥ P.2)^2<1)
    {A B : ℝ} (hA : A*(b ⬝ᵥ ex)=0) (hB : B*(b ⬝ᵥ ey)=0) (c d : ℝ) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) {G H : Family} (hG : ChartRealizes hp ht ⟨A,B,c,d⟩ f G)
    (hH : ChartRealizes hp ht ⟨-A,-B,c,d⟩ f H) (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H) {r : ℝ} (hr : 0<r) :
    iteratedDeriv 2 (longitudeMinimum G r) 0/2=iteratedDeriv 2 (longitudeMinimum H r) 0/2 := by
  have ho : oddField (firstField P b ht ⟨A,B,c,d⟩)=oddField (firstField P b ht ⟨-A,-B,c,d⟩) := by
    funext x; apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
    rw [odd_firstField_apply hp ht,odd_firstField_apply hp ht]
    dsimp only
    simp only [neg_mul,hA,hB,neg_zero,zero_mul,add_zero,zero_add]
  rw [actual_quadratic_odd hp ht hgen hf hG hg hr,actual_quadratic_odd hp ht hgen hf hH hh hr,ho]
  simp only [mixed_ab_cd_zero_tensor hp ht hA hB c d f hf]

end Petersen.GaugeComparison
