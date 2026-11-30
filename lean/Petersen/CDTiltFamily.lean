import Petersen.CDLongitudeGauge
import Petersen.ParametricAngularMinimum
import Petersen.TiltedForcingRealization

/-! # A smooth finite-parameter family for the odd cd fields on moving tori -/

noncomputable section
open Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation FlatCoordinates Background Perturbation MetricFamily MixedHalfTurn
local notation "T" => Background.Total
abbrev CDWeights := ℝ × ℝ × Vec
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100

section
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem cross_smooth {u v : Z → Vec} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun z=>u z ⨯₃ v z) :=
  ((crossProduct : Vec →ₗ[ℝ] Vec →ₗ[ℝ] Vec).toContinuousBilinearMap.contDiff.comp hu).clm_apply hv

theorem dot_smooth {u v : Z → Vec} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun z=>u z ⬝ᵥ v z) :=
  ContDiff.sum fun i _=>((ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).contDiff.comp hu).mul ((ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).contDiff.comp hv)

theorem transverse_smooth {b e : Z → Vec} (hb : ContDiff ℝ ∞ b) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (fun z=>transverseAxis (b z) (e z)) := he.sub ((dot_smooth he hb).smul hb)

theorem circle_smooth {p b : Z → Vec} {θ : Z → ℝ} (hp : ContDiff ℝ ∞ p) (hb : ContDiff ℝ ∞ b) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (fun z=>circle (p z) (b z) (θ z)) :=
  ((Real.contDiff_cos.comp hθ).smul hp).add ((Real.contDiff_sin.comp hθ).smul (cross_smooth hb hp))

theorem cartesian_param_smooth {P : Z → T} {b : Z → Vec} {x : Z → E₄} (hp : ContDiff ℝ ∞ P) (hb : ContDiff ℝ ∞ b) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun z=>param (P z) (b z) (x z)) := by
  have h {p : Z → Vec} (hp' : ContDiff ℝ ∞ p) (i : Fin 2) : ContDiff ℝ ∞ (fun z=>sphereVector (p z) (b z) ((x z).1 i) ((x z).2 i)) := by
    have hu := (EuclideanSpace.proj i : E₂ →L[ℝ] ℝ).contDiff.comp hx.fst
    have hv := (EuclideanSpace.proj i : E₂ →L[ℝ] ℝ).contDiff.comp hx.snd
    exact ((Real.contDiff_cos.comp hv).smul (circle_smooth hp' hb hu)).add ((Real.contDiff_sin.comp hv).smul hb)
  exact (h hp.fst 0).prodMk (h hp.snd 1)

theorem tilted_points_smooth {q v : Z → Angle} (hq : ContDiff ℝ ∞ q) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun z=>points (q z) (v z)) :=
  (circle_smooth (east_smooth.comp hq) (axis_smooth.comp hq) hv.fst).prodMk
    (circle_smooth (east_smooth.comp hq) (axis_smooth.comp hq) hv.snd)

end

/-- Amplitudes for the two principal odd fields and an independent vector coefficient
for the remaining K_b ⊙ V_e term. -/
def cdTestField (P : T) (b : Vec) {t : ℝ} (ht : 0<t) (a : CDWeights) : MetricField := fun x=>
  let Q := param P b x
  let h:=sym (flat Q ht (rotation Q b)) (flat Q ht (V Q a.2.2))
  metricField P b t x+cdGaugeField P b ht a.1 a.2.1 x+
    h.toContinuousBilinearMap.bilinearComp (fderiv ℝ (param P b) x) (fderiv ℝ (param P b) x)

theorem cdTestField_apply (P : T) (b : Vec) {t : ℝ} (ht : 0<t) (a : CDWeights) (x U W : E₄) :
    let Q:=param P b x
    let u:=fderiv ℝ (param P b) x U
    let w:=fderiv ℝ (param P b) x W
    let K:=fun z=>flat Q ht (rotation Q z)
    let v:=fun z=>flat Q ht (V Q z)
    cdTestField P b ht a x U W = metric Q ht u w+
      (a.1*sym (K (transverseAxis b ez)) (K b) u w+a.2.1*sym (K (transverseAxis b ex)) (v b) u w)+
      sym (K b) (v a.2.2) u w := by
  intro Q u w K v; rw [cdTestField,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,metricField_apply P b ht]
  rfl

def cdTest (v w : Angle) {t : ℝ} (ht : 0<t) (z : (ℝ × CDWeights) × E₄) :=
  cdTestField (points (z.1.1 • w) v) (axis (z.1.1 • w)) ht z.1.2 z.2

theorem cdTest_smooth (v w : Angle) {t : ℝ} (ht : 0<t) : ContDiff ℝ ∞ (cdTest v w ht) := by
  let Z:= (ℝ × CDWeights) × E₄
  let τ:=fun z : Z=>z.1.1 • w
  let P:=fun z=>points (τ z) v
  let b:=fun z=>axis (τ z)
  let R:=fun z : Z=>param (P z) (b z) z.2
  have hτ : ContDiff ℝ ∞ τ:=contDiff_fst.fst.smul contDiff_const
  have hP : ContDiff ℝ ∞ P:=tilted_points_smooth hτ contDiff_const
  have hb : ContDiff ℝ ∞ b:=axis_smooth.comp hτ
  have hR : ContDiff ℝ ∞ R:=cartesian_param_smooth hP hb contDiff_snd
  let D:=fun z : Z=>fderiv ℝ (param (P z) (b z)) z.2
  have hD : ContDiff ℝ ∞ D := by
    apply ContDiff.fderiv (f:=fun (z : Z) x=>param (P z) (b z) x) (g:=Prod.snd)
    · exact cartesian_param_smooth (hP.comp contDiff_fst) (hb.comp contDiff_fst) contDiff_snd
    · exact contDiff_snd
    · simp
  have hK {e : Z → Vec} (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (fun z=>rotation (R z) (e z)) :=
    (Cheeger.rotationL.contDiff.comp hR).clm_apply he
  have hV {e : Z → Vec} (he : ContDiff ℝ ∞ e) : ContDiff ℝ ∞ (fun z=>V (R z) (e z)) :=
    contDiff_const.prodMk (cross_smooth he hR.snd)
  have hm {u w : Z → T} (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (fun z=>metric (R z) ht (u z) (w z)) := by
    simp only [←Cheeger.ambientForm_apply ht]
    exact (((contMDiff_iff_contDiff.mp (Cheeger.ambientForm_smooth ht)).comp hR).clm_apply hu).clm_apply hw
  apply contDiff_clm_apply_iff.mpr; intro U; apply contDiff_clm_apply_iff.mpr; intro W
  have hu := hD.clm_apply (contDiff_const (c:=U))
  have hw := hD.clm_apply (contDiff_const (c:=W))
  have ha : ContDiff ℝ ∞ (fun z : Z=>z.1.2.1) := contDiff_fst.snd.fst
  have hc : ContDiff ℝ ∞ (fun z : Z=>z.1.2.2.1) := contDiff_fst.snd.snd.fst
  have hE : ContDiff ℝ ∞ (fun z : Z=>z.1.2.2.2) := contDiff_fst.snd.snd.snd
  simp only [cdTest,cdTestField_apply,sym_apply,flat,LinearMap.coe_mk,AddHom.coe_mk]
  change ContDiff ℝ ∞ (fun z=>metric (R z) ht (D z U) (D z W)+
    (z.1.2.1*((metric (R z) ht (rotation (R z) (transverseAxis (b z) ez)) (D z U)*metric (R z) ht (rotation (R z) (b z)) (D z W)+
      metric (R z) ht (rotation (R z) (b z)) (D z U)*metric (R z) ht (rotation (R z) (transverseAxis (b z) ez)) (D z W))/2)+
     z.1.2.2.1*((metric (R z) ht (rotation (R z) (transverseAxis (b z) ex)) (D z U)*metric (R z) ht (V (R z) (b z)) (D z W)+
      metric (R z) ht (V (R z) (b z)) (D z U)*metric (R z) ht (rotation (R z) (transverseAxis (b z) ex)) (D z W))/2))+
    (metric (R z) ht (rotation (R z) (b z)) (D z U)*metric (R z) ht (V (R z) z.1.2.2.2) (D z W)+
      metric (R z) ht (V (R z) z.1.2.2.2) (D z U)*metric (R z) ht (rotation (R z) (b z)) (D z W))/2)
  have hsym {A B : Z → T} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
      ContDiff ℝ ∞ (fun z=>(metric (R z) ht (A z) (D z U)*metric (R z) ht (B z) (D z W)+
        metric (R z) ht (B z) (D z U)*metric (R z) ht (A z) (D z W))/2) :=
    (((hm hA hu).mul (hm hB hw)).add ((hm hB hu).mul (hm hA hw))).div_const 2
  exact ((hm hu hw).add ((ha.mul (hsym (hK (transverse_smooth hb (contDiff_const (c:=ez)))) (hK hb))).add
    (hc.mul (hsym (hK (transverse_smooth hb (contDiff_const (c:=ex)))) (hV hb))))).add (hsym (hK hb) (hV hE))

end Petersen.GaugeComparison
