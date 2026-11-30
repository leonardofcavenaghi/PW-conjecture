import Petersen.CDMixedRemainder

/-! # Angular curvature of the mixed cd remainder after the principal gauge comparison -/

noncomputable section
open Matrix
open scoped Matrix ContDiff
namespace Petersen.GaugeComparison
open Background AngularChart AngularVariation FlatCoordinates Perturbation MetricFamily MixedHalfTurn

def angularHessian (f : Angle → ℝ) (U W : Angle) := iteratedFDeriv ℝ 2 f 0 ![U,W]

private theorem hessian_mixed {f g h k R : Angle → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h)
    (hk : ContDiff ℝ 2 k) (hR : ContDiff ℝ 2 R)
    (he : ∀ q,((f q-g q)-(h q-k q))/2=a+b*R q) (U W : Angle) :
    ((angularHessian f U W-angularHessian g U W)-(angularHessian h U W-angularHessian k U W))/2=
      b*angularHessian R U W := by
  have e : (1/2:ℝ) • ((f-g)-(h-k))=(fun _=>a)+b • R := by
    funext q
    simpa only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,one_div,div_eq_inv_mul,mul_one] using he q
  have m:=congrArg (fun f : Angle → ℝ =>iteratedFDeriv ℝ 2 f 0 ![U,W]) e
  have hfg : ContDiff ℝ 2 (f-g):=hf.sub hg
  have hhk : ContDiff ℝ 2 (h-k):=hh.sub hk
  have hdiff : ContDiff ℝ 2 ((f-g)-(h-k)):=hfg.sub hhk
  have hscaled : ContDiff ℝ 2 (b • R):=hR.const_smul b
  change iteratedFDeriv ℝ 2 ((1/2:ℝ) • ((f-g)-(h-k))) 0 ![U,W]=iteratedFDeriv ℝ 2 ((fun _=>a)+b • R) 0 ![U,W] at m
  simp only [iteratedFDeriv_const_smul_apply (x:=0) hdiff.contDiffAt,
    iteratedFDeriv_sub_apply hfg.contDiffAt hhk.contDiffAt,iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt,
    iteratedFDeriv_sub_apply hh.contDiffAt hk.contDiffAt,iteratedFDeriv_add_apply (contDiffAt_const (n:=2)) hscaled.contDiffAt,
    iteratedFDeriv_const_smul_apply hR.contDiffAt,iteratedFDeriv_const_of_ne (by decide : 2≠0),Pi.zero_apply,zero_add,
    ContinuousMultilinearMap.sub_apply,ContinuousMultilinearMap.smul_apply,smul_eq_mul] at m
  simpa only [angularHessian,one_div,div_eq_inv_mul,mul_one] using m

theorem cdTransverseScalar_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {P : Z → Background.Total} {b : Z → Vec} {q : Z → Angle} {t : ℝ} (ht : 0<t)
    (hP : ContDiff ℝ ∞ P) (hb : ContDiff ℝ ∞ b) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun z=>cdTransverseScalar (P z) (b z) ht (q z)) := by
  have hQ:=cartesian_param_smooth hP hb (angleInclude.contDiff.comp hq)
  have he:=transverse_smooth hb (contDiff_const (c:=ez))
  have hK:=(Cheeger.rotationL.contDiff.comp hQ).clm_apply he
  have hV : ContDiff ℝ ∞ (fun z=>V (torusPoint (P z) (b z) (q z)) (transverseAxis (b z) ez)) :=
    contDiff_const.prodMk (cross_smooth he hQ.snd)
  simp only [cdTransverseScalar,←Cheeger.ambientForm_apply ht]
  exact (((contMDiff_iff_contDiff.mp (Cheeger.ambientForm_smooth ht)).comp hQ).clm_apply hK).clm_apply hV

private theorem gram_smooth (P : Background.Total) (b : Vec) {t : ℝ} (ht : 0<t) (d : ℝ) (U W : Angle) :
    ContDiff ℝ ∞ (cdGram P b ht d U W) := by
  have hQ:= (param_smooth P b).comp angleInclude.contDiff
  have hK (a : Vec) := (Cheeger.rotationL.contDiff.comp hQ).clm_apply (contDiff_const (c:=a))
  change ContDiff ℝ ∞ (fun q=>metric (torusPoint P b q) ht (rotation (torusPoint P b q) _) (rotation (torusPoint P b q) _)/4)
  simp only [←Cheeger.ambientForm_apply ht]
  exact ((((contMDiff_iff_contDiff.mp (Cheeger.ambientForm_smooth ht)).comp hQ).clm_apply (hK _)).clm_apply (hK _)).div_const 4

private theorem second_smooth {P : Background.Total} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (a : Amplitudes) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) (U W : Angle) :
    ContDiff ℝ ∞ (secondAngular hp ht a f U W) := by
  obtain ⟨G,hs,hG⟩:=exists_angular_realization hp ht a hf
  rw [←hG.second_field hs]
  exact ((slice_smooth (timeD_smooth (timeD_smooth hs)) 0 (angleInclude U) (angleInclude W)).comp
    (affine_smooth 0 angleInclude)).div_const 2

def cdTransverseOperator (P : Background.Total) (b : Vec) {t : ℝ} (ht : 0<t) :=
  let H:=angularHessian (cdTransverseScalar P b ht)
  cdHorizontalFactor b t X Y*H X Y-
    (cdHorizontalFactor b t Y Y*H X X+cdHorizontalFactor b t X X*H Y Y)/2

def entryOperator (h : Angle → Angle → Angle → ℝ) := operator (h X X) (h Y Y) (h X Y) 0

theorem cd_remainder_operator {P : Background.Total} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) :
    let S (d : ℝ):=entryOperator (secondAngular hp ht ⟨0,0,1,d⟩ f)
    let G (d : ℝ):=entryOperator (cdGram P b ht d)
    ((S 1-G 1)-(S (-1)-G (-1)))/2=(ex ⬝ᵥ b)*cdTransverseOperator P b ht := by
  intro S G
  have h (U W I J : Angle) := hessian_mixed (f:=secondAngular hp ht ⟨0,0,1,1⟩ f U W)
    (g:=cdGram P b ht 1 U W) (h:=secondAngular hp ht ⟨0,0,1,-1⟩ f U W) (k:=cdGram P b ht (-1) U W)
    (R:=cdTransverseScalar P b ht) (a:=cdParallel b t U W) (b:=(ex ⬝ᵥ b)*cdHorizontalFactor b t U W)
    ((second_smooth hp ht _ hf _ _).of_le (by decide)) ((gram_smooth P b ht _ _ _).of_le (by decide))
    ((second_smooth hp ht _ hf _ _).of_le (by decide)) ((gram_smooth P b ht _ _ _).of_le (by decide))
    ((cdTransverseScalar_smooth ht (contDiff_const (c:=P)) (contDiff_const (c:=b)) (contDiff_id (E:=Angle))).of_le (by decide))
    (fun q=>by simpa only [mul_assoc] using cd_remainder_entry hp ht f hf U W q) I J
  change ((entryOperator _-entryOperator _)-(entryOperator _-entryOperator _))/2=_
  simp only [entryOperator,operator,cdTransverseOperator,angularHessian] at *
  linear_combination h X Y X Y-h Y Y X X/2-h X X Y Y/2

end Petersen.GaugeComparison
