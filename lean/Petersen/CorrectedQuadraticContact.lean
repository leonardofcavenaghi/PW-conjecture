import Petersen.NorthQuadraticChannels
import Petersen.PureCDTiltBound

/-! # Equatorial contact of the fully corrected quadratic coefficient -/

noncomputable section
namespace Petersen.MixedHalfTurn
open Background Perturbation MetricFamily CompactPlanes AngularVariation AngularChart GaugeComparison Filter Topology
open scoped ContDiff Matrix Manifold
set_option maxHeartbeats 800000

private theorem mixed_north {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (A B : ℝ) (z : Angle) : physicalMixed ht hf A B (0,z)=0 := by
  let e : Angle → Angle × Angle := fun v => (0,v)
  have he : ContDiff ℝ ∞ e := contDiff_const.prodMk contDiff_id
  apply dense_genericPhase.induction (P:=fun v => physicalMixed ht hf A B (0,v)=0) _
    (isClosed_eq ((physicalMixed_smooth ht hf A B).comp he).continuous continuous_const) z
  intro v hv
  rw [physicalMixed_actual ht hf A B (r:=1) zero_lt_one _ _ hv]
  apply actualMixed_zero_axis ht hf zero_lt_one _ _ hv <;> simp [ez,ex,ey]

private theorem reduced_expansion {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (c d : ℝ) (q z : Angle) :
    tiltedQuadratic ht ![1,1,c,d] hf q z=tiltedQuadratic ht ![1,1,0,0] hf q z+
      c*crossAC ht hf 1 1 q z+(2*d)*physicalMixed ht hf 1 1 (q,z)+
      tiltedQuadratic ht ![0,0,c,d] hf q z := by
  have h := tilted_quadratic_expansion ht hf hχ 1 1 c d q z
  have k := tilted_quadratic_expansion ht hf hχ 0 0 c d q z
  obtain ⟨T,hT⟩ := tilted_bilinear ht hf hχ q z
  have h0 : (![0,0,0,0] : AmplitudeSpace)=0 := by ext i; fin_cases i <;> rfl
  have e0 : tiltedQuadratic ht ![0,0,0,0] hf q z=0 := by rw [hT,h0]; simp
  have e1 : crossAC ht hf 0 0 q z=0 := by simp [crossAC]
  have e2 : physicalMixed ht hf 0 0 (q,z)=0 := by simp [physicalMixed]
  rw [e0,e1,e2] at k
  linarith only [h,k]

private theorem zero_tilt_derivative {g : Angle → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ w : Angle, HasDerivAt (fun u : ℝ=>g (u • w)) 0 0) : HasFDerivAt (𝕜:=ℝ) g 0 0 := by
  have e : fderiv ℝ g 0=0 := by
    apply ContinuousLinearMap.ext
    intro w
    have H : HasFDerivAt g (fderiv ℝ g 0) ((fun u : ℝ=>u • w) 0) := by simpa using (hg.differentiable (by simp) 0).hasFDerivAt
    have L : HasDerivAt (fun u : ℝ=>u • w) w 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const w
    exact (H.comp_hasDerivAt 0 L).unique (h w)
  rw [←e]
  exact (hg.differentiable (by simp) 0).hasFDerivAt

private theorem mixed_jet {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (z : Angle)
    (hforce : ∀ w, physicalForcing ht hf 1 0 w z=0 ∧ physicalForcing ht hf 0 1 w z=0) :
    HasFDerivAt (𝕜:=ℝ) (fun q => physicalMixed ht hf 1 1 (q,z)) 0 0 := by
  let e : Angle → Angle × Angle := fun q => (q,z)
  have he : ContDiff ℝ ∞ e := contDiff_id.prodMk contDiff_const
  let g := fun q : Angle => physicalMixed ht hf 1 1 (q,z)
  have hg : ContDiff ℝ ∞ g := (physicalMixed_smooth ht hf 1 1).comp he
  apply zero_tilt_derivative hg
  intro w
  have h₁ := forcing_line ht hf 1 0 w z
  have h₂ := forcing_line ht hf 0 1 w z
  rw [(hforce w).1] at h₁
  rw [(hforce w).2] at h₂
  change HasDerivAt (fun s : ℝ => physicalMixed ht hf 1 1 (s • w,z)) 0 0
  simp_rw [physicalMixed_add_axes ht hf hχ 1 1]
  simpa only [zero_add] using h₁.add h₂

private theorem corrected_even {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hi : ReflectionInvariant f)
    {u v : Petersen.Total → ℝ} (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v)
    (A B c : ℝ) (q z : Angle) :
    tiltedQuadratic ht ![A,B,c,0] (smooth_addMixed hf hu hv) (-q) z =
      tiltedQuadratic ht ![A,B,c,0] (smooth_addMixed hf hu hv) q z := by
  have keep (x : Angle) : tiltedQuadratic ht ![A,B,c,0] (smooth_addMixed hf hu hv) x z =
      tiltedQuadratic ht ![A,B,c,0] hf x z := by
    apply sub_eq_zero.mp
    rw [tiltedQuadratic_addMixed_all ht _ hf hu hv]
    simp [mixedWeight,amplitudes,Matrix.cons_val_three]
  rw [keep,keep]
  simpa only [neg_zero] using tiltedQuadratic_equator_reflect ht A B c 0 hf hi q z

/-- After the two mixed forcings are cancelled, the full reduced quadratic
vanishes to first order at every phase on the equatorial torus. -/
theorem corrected_quadratic_contact {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (hi : ReflectionInvariant f)
    {u v : Petersen.Total → ℝ} (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v)
    (hbase : ∀ z, tiltedQuadratic ht ![1,1,0,0] hf 0 z=0)
    (hforce : ∀ w z, physicalForcing ht (smooth_addMixed hf hu hv) 1 0 w z=0 ∧
      physicalForcing ht (smooth_addMixed hf hu hv) 0 1 w z=0) (c d : ℝ) (z : Angle) :
    tiltedQuadratic ht ![1,1,c,d] (smooth_addMixed hf hu hv) 0 z=0 ∧
    fderiv ℝ (fun q=>tiltedQuadratic ht ![1,1,c,d] (smooth_addMixed hf hu hv) q z) 0=0 := by
  let h' := smooth_addMixed hf hu hv
  have hχ' : ∀ p,(addMixed f u v p).chi=0 := hχ
  have hp := pure_cd_north ht c d h' hχ' z
  have h0 : tiltedQuadratic ht ![1,1,0,0] h' 0 z=0 := by
    have h := tiltedQuadratic_addMixed_all ht (![1,1,0,0] : AmplitudeSpace) hf hu hv 0 z
    simp only [hbase,sub_zero] at h
    exact h.trans (by simp [mixedWeight,amplitudes,Matrix.cons_val_three])
  have hz := crossAC_north ht h' 1 1 z
  have hm := mixed_north ht h' 1 1 z
  refine ⟨by rw [reduced_expansion ht h' hχ' c d 0 z,h0,hz,hm,hp.1]; ring,?_⟩
  let D := fun q : Angle => tiltedQuadratic ht ![1,1,0,0] h' q z
  let C := fun q : Angle => crossAC ht h' 1 1 q z
  have hd : ContDiff ℝ ∞ D := scalar_tilt_smooth ht _ h' z
  have hc : ContDiff ℝ ∞ C := ((scalar_tilt_smooth ht _ h' z).sub (scalar_tilt_smooth ht _ h' z)).div_const _
  have heD : ∀ q,D (-q)=D q := fun q=>corrected_even ht hf hi hu hv 1 1 0 q z
  have heC : ∀ q,C (-q)=C q := by
    intro q
    simp only [C,crossAC,corrected_even ht hf hi hu hv]
  have dD := (hd.differentiable (by simp) 0).hasFDerivAt
  have dC := (hc.differentiable (by simp) 0).hasFDerivAt
  rw [even_fderiv_zero heD] at dD
  rw [even_fderiv_zero heC] at dC
  have dM := mixed_jet ht h' hχ' z (fun w=>hforce w z)
  have dP := ((scalar_tilt_smooth ht ![0,0,c,d] h' z).differentiable (by simp) 0).hasFDerivAt
  rw [hp.2] at dP
  rw [funext (fun q=>reduced_expansion ht h' hχ' c d q z)]
  simpa only [smul_zero,add_zero] using (((dD.add (dC.const_mul c)).add (dM.const_mul (2*d))).add dP).fderiv

end Petersen.MixedHalfTurn
