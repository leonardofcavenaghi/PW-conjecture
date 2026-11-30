import Petersen.CDRemainderOperator

/-! # The physical cd quadratic has zero value and differential along the north-axis torus -/

noncomputable section
open Matrix Filter Topology
open scoped Matrix ContDiff
namespace Petersen.GaugeComparison
open Background FlatCoordinates AngularChart AngularVariation MetricFamily Perturbation MixedHalfTurn

private theorem moving_hessian {K : ℝ × Angle → ℝ} (hK : ContDiff ℝ ∞ K) (I J : Angle) :
    ContDiff ℝ ∞ (fun u : ℝ=>angularHessian (fun x=>K (u,x)) I J) := by
  let L : Angle →L[ℝ] ℝ × Angle:=ContinuousLinearMap.inr ℝ ℝ Angle
  have H (u : ℝ) : angularHessian (fun x=>K (u,x)) I J=fderiv ℝ (fderiv ℝ K) (u,0) (L I) (L J) := by
    let F:=fun z : ℝ × Angle=>K ((u,0)+z)
    have hF : ContDiff ℝ 2 F:=(hK.of_le (by decide) : ContDiff ℝ 2 K).comp (contDiff_const.add contDiff_id)
    have e : (fun x=>K (u,x))=F ∘ L := by funext x; simp [F,L]
    unfold angularHessian
    rw [e,L.iteratedFDeriv_comp_right hF _ (by simp),map_zero]
    dsimp only [F]
    rw [iteratedFDeriv_comp_add_left,add_zero,ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply]
    rfl
  simp_rw [H]
  have hD:=((hK.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).comp
    ((contDiff_id (E:=ℝ)).prodMk (contDiff_const (c:=(0:Angle))))
  exact (hD.clm_apply (contDiff_const (c:=L I))).clm_apply (contDiff_const (c:=L J))

theorem cdTransverse_contact {t : ℝ} (ht : 0<t) (v w : Angle) :
    HasDerivAt (fun u : ℝ=>(ex ⬝ᵥ axis (u • w))*cdTransverseOperator (points (u • w) v) (axis (u • w)) ht) 0 0 := by
  let P:=fun u : ℝ=>points (u • w) v
  let b:=fun u : ℝ=>axis (u • w)
  let R:=fun z : ℝ × Angle=>cdTransverseScalar (P z.1) (b z.1) ht z.2
  have hq : ContDiff ℝ ∞ (fun u : ℝ=>u • w):=contDiff_id.smul contDiff_const
  have hb: ContDiff ℝ ∞ b:=axis_smooth.comp hq
  have hP: ContDiff ℝ ∞ P:=tilted_points_smooth hq contDiff_const
  have hR: ContDiff ℝ ∞ R:=cdTransverseScalar_smooth ht (hP.comp contDiff_fst) (hb.comp contDiff_fst) contDiff_snd
  have hF (U W : Angle) : ContDiff ℝ ∞ (fun u=>cdHorizontalFactor (b u) t U W) :=
    contDiff_const.mul (dot_smooth (contDiff_const (c:=ez)) hb)
  have hOp : ContDiff ℝ ∞ (fun u=>cdTransverseOperator (P u) (b u) ht) :=
    ((hF X Y).mul (moving_hessian hR X Y)).sub (((hF Y Y).mul (moving_hessian hR X X) |>.add
      ((hF X X).mul (moving_hessian hR Y Y))).div_const 2)
  have hx : ex ⬝ᵥ b 0=0 := by norm_num [b,ex,ez,dotProduct,Fin.sum_univ_three]; exact Or.inl rfl
  have hz : transverseAxis (b 0) ez=0 := by norm_num [b,transverseAxis,ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  have he : cdTransverseScalar (P 0) (b 0) ht=fun _=>0 := by
    funext x
    simp only [cdTransverseScalar,hz,map_zero,←Cheeger.ambientForm_apply ht,ContinuousLinearMap.zero_apply]
  have h₀ : cdTransverseOperator (P 0) (b 0) ht=0 := by
    simp [cdTransverseOperator,he,angularHessian,iteratedFDeriv_const_of_ne (by decide : 2≠0)]
  have hprod:=((dot_smooth (contDiff_const (c:=ex)) hb).differentiable (by simp) 0).hasDerivAt.mul (hOp.differentiable (by simp) 0).hasDerivAt
  simpa only [h₀,hx,zero_mul,mul_zero,add_zero] using hprod

end Petersen.GaugeComparison

namespace Petersen.MixedHalfTurn
open Background FlatCoordinates AngularChart AngularVariation MetricFamily Perturbation GaugeComparison

/-- The polarized coefficient multiplying the product of the c and d amplitudes. -/
def physicalCD {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) (z : Angle × Angle) :=
  (tiltedQuadratic ht ![0,0,1,1] hf z.1 z.2-tiltedQuadratic ht ![0,0,1,-1] hf z.1 z.2)/2

theorem physicalCD_smooth {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) :
    ContDiff ℝ ∞ (physicalCD ht hf) := ((tiltedQuadratic_smooth ht _ hf).sub (tiltedQuadratic_smooth ht _ hf)).div_const 2

private def rawGap {t : ℝ} (ht : 0<t) (q v : Angle) (r d : ℝ) :=
  iteratedDeriv 2 (longitudeMinimum (cdRawTest q v ht 1 d) r) 0/2-
  iteratedDeriv 2 (longitudeMinimum (cdPrincipalTest q v ht 1 d) r) 0/2

private theorem physicalCD_generic {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (q v : Angle) (hv : genericPhase v) {r : ℝ} (hr : 0<r) :
    physicalCD ht hf (q,v)=(rawGap ht q v r 1-rawGap ht q v r (-1))/2+
      (ex ⬝ᵥ axis q)*cdTransverseOperator (points q v) (axis q) ht := by
  let P:=points q v
  let b:=axis q
  let hp:=equatorial q v
  let S (d : ℝ):=entryOperator (secondAngular hp ht ⟨0,0,1,d⟩ f)
  let G (d : ℝ):=entryOperator (cdGram P b ht d)
  have he (d : ℝ) : tiltedQuadratic ht ![0,0,1,d] hf q v=rawGap ht q v r d+(S d-G d) := by
    obtain ⟨H,hs,hH⟩:=exists_angular_realization hp ht ⟨0,0,1,d⟩ hf
    have h₁:=actual_quadratic_odd hp ht (points_generic q v hv) hf hH hs hr
    rw [tiltedQuadratic_actual ht _ hf q v hv hr]
    change iteratedDeriv 2 (actualMinimum ht ⟨0,0,1,d⟩ f r q v) 0/2=_
    rw [(actualMinimum_realizes ht hf r q v hH).iteratedDeriv_eq 2]
    have h₂:=cdGauge_reduced hp ht (points_generic q v hv) (2*(ez ⬝ᵥ b)) (d*(ez ⬝ᵥ b)) hr
    have hc : iteratedDeriv 2 (longitudeMinimum (cdPrincipalTest q v ht 1 d) r) 0/2= -G d := by
      simp only [cdPrincipalTest,cdGram,entryOperator,operator,G,P,b,mul_one,iteratedFDeriv_neg_apply,
        ContinuousMultilinearMap.neg_apply] at h₂ ⊢
      linarith
    change iteratedDeriv 2 (longitudeMinimum H r) 0/2=(iteratedDeriv 2 (longitudeMinimum (cdRawTest q v ht 1 d) r) 0/2-_) + _
    rw [hc]
    change iteratedDeriv 2 (longitudeMinimum H r) 0/2=iteratedDeriv 2 (longitudeMinimum (cdRawTest q v ht 1 d) r) 0/2+S d at h₁
    linarith
  change (tiltedQuadratic ht ![0,0,1,1] hf q v-tiltedQuadratic ht ![0,0,1,-1] hf q v)/2=_
  rw [he,he]
  have h₃ : ((S 1-G 1)-(S (-1)-G (-1)))/2=_:=cd_remainder_operator hp ht hf
  linarith

private theorem physicalCD_generic_north {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (v w : Angle) (hv : genericPhase v) :
    physicalCD ht hf (0,v)=0 ∧ HasDerivAt (fun u : ℝ=>physicalCD ht hf (u • w,v)) 0 0 := by
  obtain ⟨r,hr,h⟩:=cd_raw_contact ht v w hv
  have hgap (d : ℝ) : rawGap ht 0 v r d=0 := by simp [rawGap,cd_north_raw]
  refine ⟨by simp [physicalCD_generic ht hf _ v hv hr,hgap],?_⟩
  have ha : HasDerivAt (fun u : ℝ=>rawGap ht (u • w) v r 1) 0 0:=h 1 1
  have hb : HasDerivAt (fun u : ℝ=>rawGap ht (u • w) v r (-1)) 0 0:=h 1 (-1)
  simp_rw [physicalCD_generic ht hf _ v hv hr]
  simpa only [sub_zero,zero_div,add_zero] using ((ha.sub hb).div_const 2).add (cdTransverse_contact ht v w)

private theorem physicalCD_line {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) (v w : Angle) :
    HasDerivAt (fun u : ℝ=>physicalCD ht hf (u • w,v)) (fderiv ℝ (physicalCD ht hf) (0,v) (w,0)) 0 := by
  have hline : HasDerivAt (fun s : ℝ=>(s • w,v)) ((w,0):Angle×Angle) 0 :=
    (by simpa using (hasDerivAt_id (0:ℝ)).smul_const w : HasDerivAt (fun s : ℝ=>s • w) w 0) |>.prodMk (hasDerivAt_const 0 v)
  have he : HasFDerivAt (physicalCD ht hf) (fderiv ℝ (physicalCD ht hf) (0,v)) ((fun s : ℝ=>(s • w,v)) 0) := by
    simpa using ((physicalCD_smooth ht hf).differentiable (by simp) (0,v)).hasFDerivAt
  exact he.comp_hasDerivAt 0 hline

/-- The full geometric mixed cd term and both its north-normal derivatives vanish
at every phase, including diagonal and antidiagonal pairs. -/
theorem physicalCD_north {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) (v w : Angle) :
    physicalCD ht hf (0,v)=0 ∧ HasDerivAt (fun u : ℝ=>physicalCD ht hf (u • w,v)) 0 0 := by
  have hS:=physicalCD_smooth ht hf
  have hD:=((hS.fderiv_right (m:=∞) (by simp)).comp (contDiff_const (c:=(0:Angle)) |>.prodMk (contDiff_id (E:=Angle)))).clm_apply (contDiff_const (c:=(w,(0:Angle))))
  have z : physicalCD ht hf (0,v)=0 ∧ fderiv ℝ (physicalCD ht hf) (0,v) (w,0)=0 := by
    apply dense_genericPhase.induction (P:=fun z=>physicalCD ht hf (0,z)=0 ∧ fderiv ℝ (physicalCD ht hf) (0,z) (w,0)=0) _ _ v
    · intro x hx
      have h:=physicalCD_generic_north ht hf x w hx
      exact ⟨h.1,(physicalCD_line ht hf x w).unique h.2⟩
    · exact (isClosed_eq ((hS.comp (contDiff_const.prodMk contDiff_id)).continuous) continuous_const).inter (isClosed_eq hD.continuous continuous_const)
  exact ⟨z.1,z.2 ▸ physicalCD_line ht hf v w⟩

end Petersen.MixedHalfTurn
