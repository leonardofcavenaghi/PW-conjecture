import Petersen.CDPhysicalContact
import Petersen.TiltedQuadraticExpansion
import Petersen.NorthernTiltBound
import Petersen.TorusCubicSelection

/-! # Equatorial tilt control for every pure c,d amplitude at all Cheeger times -/

noncomputable section
open Filter Topology
open scoped Matrix ContDiff
namespace Petersen.MixedHalfTurn
open Background AngularChart AngularVariation MetricFamily Perturbation CompactPlanes GaugeComparison Certificate.BackgroundJets
set_option maxHeartbeats 700000

private theorem cd_expansion {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (c d : ℝ) (q v : Angle) :
    tiltedQuadratic ht ![0,0,c,d] hf q v=c^2*tiltedQuadratic ht ![0,0,1,0] hf q v+
      c*d*physicalCD ht hf (q,v)+d^2*tiltedQuadratic ht ![0,0,0,1] hf q v := by
  obtain ⟨T,hT⟩:=tilted_bilinear ht hf hχ q v
  let C : AmplitudeSpace:=![0,0,1,0]
  let D : AmplitudeSpace:=![0,0,0,1]
  have h (a b : ℝ): ![0,0,a,b]=a • C+b • D := by
    ext i; fin_cases i <;> simp [C,D,Matrix.cons_val_two,Matrix.cons_val_three]
  dsimp only [physicalCD]
  simp only [hT,h,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

private theorem linear_contact {C D M F : Angle → ℝ} (c d : ℝ)
    (hc : ContDiff ℝ ∞ C) (hd : ContDiff ℝ ∞ D) (hm : ContDiff ℝ ∞ M)
    (ec : ∀ q,C (-q)=C q) (ed : ∀ q,D (-q)=D q)
    (em : ∀ w : Angle, HasDerivAt (fun u : ℝ=>M (u • w)) 0 0)
    (cz : C 0=0) (dz : D 0=0) (mz : M 0=0)
    (he : ∀ q,F q=c^2*C q+c*d*M q+d^2*D q) :
    F 0=0 ∧ fderiv ℝ F 0=0 := by
  have eM : fderiv ℝ M 0=0 := by
    apply ContinuousLinearMap.ext
    intro w
    have H : HasFDerivAt M (fderiv ℝ M 0) ((fun u : ℝ=>u • w) 0) := by simpa using (hm.differentiable (by simp) 0).hasFDerivAt
    have L : HasDerivAt (fun u : ℝ=>u • w) w 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const w
    exact (H.comp_hasDerivAt 0 L).unique (em w)
  have fC := (hc.differentiable (by simp) 0).hasFDerivAt
  have fD := (hd.differentiable (by simp) 0).hasFDerivAt
  have fM := (hm.differentiable (by simp) 0).hasFDerivAt
  rw [even_fderiv_zero ec] at fC
  rw [even_fderiv_zero ed] at fD
  rw [eM] at fM
  refine ⟨by rw [he,cz,dz,mz]; ring,?_⟩
  rw [funext he]
  simpa only [smul_zero,add_zero] using (((fC.const_mul (c^2)).add (fM.const_mul (c*d))).add (fD.const_mul (d^2))).fderiv

private theorem d_square_even {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (hi : ReflectionInvariant f) (q v : Angle) :
    tiltedQuadratic ht ![0,0,0,1] hf (-q) v=tiltedQuadratic ht ![0,0,0,1] hf q v := by
  have e := tiltedQuadratic_equator_reflect ht 0 0 0 1 hf hi q v
  obtain ⟨T,hT⟩:=tilted_bilinear ht hf hχ q v
  have hn : (![0,0,0,-1] : AmplitudeSpace)= -![0,0,0,1] := by ext i; fin_cases i <;> norm_num [Matrix.cons_val_three]
  apply e.trans
  simp only [hT,hn,map_neg,LinearMap.neg_apply,neg_neg]

private theorem smooth_restrict (B : Angle → Angle → ℝ)
    (h : ContDiff ℝ ∞ (fun z : Angle × Angle=>B z.1 z.2)) (v : Angle) :
    ContDiff ℝ ∞ (fun q : Angle=>B q v) :=
  h.comp ((contDiff_id (E:=Angle)).prodMk (contDiff_const (c:=v)))

theorem scalar_tilt_smooth {t : ℝ} (ht : 0<t) (a : AmplitudeSpace)
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) (v : Angle) :
    ContDiff ℝ ∞ (fun q : Angle=>tiltedQuadratic ht a hf q v) :=
  smooth_restrict (tiltedQuadratic ht a hf) (tiltedQuadratic_smooth ht a hf) v

private theorem cd_tilt_smooth {t : ℝ} (ht : 0<t)
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) (v : Angle) :
    ContDiff ℝ ∞ (fun q : Angle=>physicalCD ht hf (q,v)) :=
  (physicalCD_smooth ht hf).comp (contDiff_id.prodMk contDiff_const)

private theorem c_square_even {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hi : ReflectionInvariant f) (q v : Angle) :
    tiltedQuadratic ht ![0,0,1,0] hf (-q) v=tiltedQuadratic ht ![0,0,1,0] hf q v := by
  simpa only [neg_zero] using tiltedQuadratic_equator_reflect ht 0 0 1 0 hf hi q v

set_option maxHeartbeats 2000000 in
private theorem pure_contact_invariant {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (hi : ReflectionInvariant f) (c d : ℝ) (v : Angle) :
    tiltedQuadratic ht ![0,0,c,d] hf 0 v=0 ∧
    fderiv ℝ (fun q => tiltedQuadratic ht ![0,0,c,d] hf q v) 0=0 :=
  linear_contact (C:=fun q=>tiltedQuadratic ht ![0,0,1,0] hf q v)
    (D:=fun q=>tiltedQuadratic ht ![0,0,0,1] hf q v) (M:=fun q=>physicalCD ht hf (q,v))
    (F:=fun q=>tiltedQuadratic ht ![0,0,c,d] hf q v) c d
    (scalar_tilt_smooth ht ![0,0,1,0] hf v) (scalar_tilt_smooth ht ![0,0,0,1] hf v)
    (cd_tilt_smooth ht hf v) (fun q=>c_square_even ht hf hi q v) (fun q=>d_square_even ht hf hχ hi q v)
    (fun w=>(physicalCD_north ht hf v w).2) (pure_north_zero ht 1 1 hf hχ v).1 (pure_north_zero ht 1 1 hf hχ v).2
    (physicalCD_north ht hf v 0).1 (fun q=>cd_expansion ht hf hχ c d q v)

/-- All-angle zero value and complete tilt differential for every pure c,d ray,
independent of the choice of the smooth quadratic corrections. -/
theorem pure_cd_north {t : ℝ} (ht : 0<t) (c d : ℝ) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (v : Angle) :
    tiltedQuadratic ht ![0,0,c,d] hf 0 v=0 ∧
    fderiv ℝ (fun q => tiltedQuadratic ht ![0,0,c,d] hf q v) 0=0 := by
  have h₀ : SmoothCorrections uncorrected:=by constructor <;> exact contMDiff_const
  have e (q : Angle) : tiltedQuadratic ht ![0,0,c,d] hf q v=tiltedQuadratic ht ![0,0,c,d] h₀ q v := by
    let a := cubicDirections 0 0 c d
    obtain ⟨g,_,_,he,hbg,hg⟩:=smooth_deformation ht (amplitudes a) hf
    have he' := he.mono (fun s hs p X Y => (hs p X Y).trans (assembled_pure_correction_independent ht c d hχ s p X Y))
    let S := (tiltedAxes q v).rotation
    let h := Real.cos_sq_add_sin_sq (v.2-v.1)
    let M := sectionalMinimum ht hg hbg S h
    exact congrArg (fun k=>1/(1+2*t)*k/2) ((flagJet_eq ht a hf S h he M 2).trans (flagJet_eq ht a h₀ S h he' M 2).symm)
  rw [e 0,funext e]
  exact pure_contact_invariant ht h₀ (fun _=>rfl) (fun _ _ _=>rfl) c d v

/-- The quantitative hypothesis for comparing the actual axial cubic with the
torus cubic holds for all amplitudes and every positive background time. -/
theorem pure_cd_tilt_bound {t : ℝ} (ht : 0<t) (c d : ℝ) (hf : SmoothCorrections uncorrected) :
    EquatorialTiltBound ht (Certificate.BackgroundJets.cdDirection c d) hf :=
  equatorialTiltBound_of_tilted ht _ hf (tiltedQuadratic_smooth ht _ hf)
    (fun v=>(pure_cd_north ht c d hf (fun _=>rfl) v).1) (fun v=>(pure_cd_north ht c d hf (fun _=>rfl) v).2)

end Petersen.MixedHalfTurn
