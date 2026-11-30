import Petersen.TiltedPhysicalJets
import Petersen.PhysicalFlagJets

/-! # The smooth mixed normal forcings and their global Fourier corrections -/

noncomputable section
open Filter Topology Matrix
open scoped ContDiff Matrix Manifold
namespace Petersen.MixedHalfTurn
open Background Perturbation AngularChart AngularVariation MetricFamily GaugeComparison CompactPlanes TorusExtension
local notation "Z" => Angle × Angle

theorem tiltedQuadratic_smooth {t : ℝ} (ht : 0<t) (a : AmplitudeSpace) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) : ContDiff ℝ ∞ (fun z : Z=>tiltedQuadratic ht a hf z.1 z.2) := by
  let F := fun z : Z=>tiltedAxes z.1 z.2
  have hb : ContDiff ℝ ∞ (fun z : Z=>axis z.1) := axis_smooth.comp contDiff_fst
  have he : ContDiff ℝ ∞ (fun z : Z=>east z.1) := east_smooth.comp contDiff_fst
  have hcross : ContDiff ℝ ∞ (fun z : Z=>axis z.1 ⨯₃ east z.1) :=
    ((crossProduct : Vec →ₗ[ℝ] Vec →ₗ[ℝ] Vec).toContinuousBilinearMap.contDiff.comp hb).clm_apply he
  have hp : ContDiff ℝ ∞ (fun z : Z=>(F z).p) :=
    ((Real.contDiff_cos.comp contDiff_snd.fst).smul he).add ((Real.contDiff_sin.comp contDiff_snd.fst).smul hcross)
  have hδ : ContDiff ℝ ∞ (fun z : Z=>z.2.2-z.2.1) := contDiff_snd.snd.sub contDiff_snd.fst
  have hjet:=flagJet_axes_smooth ht a hf 2 F hp hb (Real.contDiff_cos.comp hδ) (Real.contDiff_sin.comp hδ) (fun z=>Real.cos_sq_add_sin_sq _)
  exact (contDiff_const.mul hjet).div_const 2

def physicalMixed {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) (A B : ℝ) (z : Z) : ℝ :=
  let Q := fun (u d : ℝ)=>tiltedQuadratic ht ![u*A,u*B,0,d] hf z.1 z.2
  (Q 1 1-Q (-1) 1-Q 1 (-1)+Q (-1) (-1))/8

theorem physicalMixed_smooth {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (A B : ℝ) : ContDiff ℝ ∞ (physicalMixed ht hf A B) :=
  (((tiltedQuadratic_smooth ht _ hf).sub (tiltedQuadratic_smooth ht _ hf)).sub
    (tiltedQuadratic_smooth ht _ hf) |>.add (tiltedQuadratic_smooth ht _ hf)).div_const 8

theorem physicalMixed_actual {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (A B : ℝ) {r : ℝ} (hr : 0<r) (q v : Angle) (hv : genericPhase v) :
    physicalMixed ht hf A B (q,v)=actualMixed ht f A B r q v := by
  simp only [physicalMixed,tiltedQuadratic_actual ht _ hf q v hv hr]
  rfl

def physicalForcing {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) (A B : ℝ) (w v : Angle) :=
  fderiv ℝ (physicalMixed ht hf A B) (0,v) (w,0)

theorem physicalForcing_smooth {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (A B : ℝ) (w : Angle) : ContDiff ℝ ∞ (physicalForcing ht hf A B w) :=
  (((physicalMixed_smooth ht hf A B).fderiv_right (m:=∞) (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

theorem physicalForcing_actual {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (A B : ℝ) {r : ℝ} (hr : 0<r) (w v : Angle) (hv : genericPhase v) :
    physicalForcing ht hf A B w v=normalForcing ht f A B r w v := by
  have hline : HasDerivAt (fun s : ℝ=>(s • w,v)) ((w,0):Z) 0 := by
    apply HasDerivAt.prodMk
    · simpa using (hasDerivAt_id (0:ℝ)).smul_const w
    · exact hasDerivAt_const 0 v
  have h := ((physicalMixed_smooth ht hf A B).differentiable (by simp) (0,v)).hasFDerivAt
  have h' : HasDerivAt (fun s : ℝ=>physicalMixed ht hf A B (s • w,v)) (physicalForcing ht hf A B w v) 0 := by
    have he : HasFDerivAt (physicalMixed ht hf A B) (fderiv ℝ (physicalMixed ht hf A B) (0,v)) ((fun s : ℝ=>(s • w,v)) 0) := by simpa using h
    exact he.comp_hasDerivAt 0 hline
  change _=deriv (fun u : ℝ=>actualMixed ht f A B r (u • w) v) 0
  rw [←show (fun u : ℝ=>physicalMixed ht hf A B (u • w,v))=(fun u : ℝ=>actualMixed ht f A B r (u • w) v) from funext fun _=>physicalMixed_actual ht hf A B hr _ v hv]
  exact h'.deriv.symm

theorem physicalForcing_represents {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (A B : ℝ) (w : Angle) : RepresentsNormal ht f A B w (physicalForcing ht hf A B w) := by
  intro v hv
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with r hr
  exact (physicalForcing_actual ht hf A B hr w v hv).symm

/-- The entire normal covector has exactly one potentially nonzero component in
each channel, including at the exceptional phase. -/
theorem physicalForcing_components {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (v w : Angle) :
    physicalForcing ht hf 1 0 w v=w.1*physicalForcing ht hf 1 0 (1,0) v ∧
    physicalForcing ht hf 0 1 w v=w.2*physicalForcing ht hf 0 1 (0,1) v := by
  have hz (v : Angle) : physicalForcing ht hf 1 0 (0,1) v=0 ∧ physicalForcing ht hf 0 1 (1,0) v=0 := by
    apply dense_genericPhase.induction (P:=fun v=>physicalForcing ht hf 1 0 (0,1) v=0 ∧ physicalForcing ht hf 0 1 (1,0) v=0) _ _ v
    · intro v hv
      rw [physicalForcing_actual ht hf 1 0 zero_lt_one _ _ hv,physicalForcing_actual ht hf 0 1 zero_lt_one _ _ hv]
      exact forcing_transverse_zero ht hf v hv zero_lt_one
    · exact (isClosed_eq (physicalForcing_smooth ht hf 1 0 _).continuous continuous_const).inter
        (isClosed_eq (physicalForcing_smooth ht hf 0 1 _).continuous continuous_const)
  have hw : ((w,0):Z)=w.1 • (((1,0),0):Z)+w.2 • (((0,1),0):Z) := by ext <;> simp
  have he (A B : ℝ) : physicalForcing ht hf A B w v=w.1*physicalForcing ht hf A B (1,0) v+w.2*physicalForcing ht hf A B (0,1) v := by
    unfold physicalForcing; rw [hw,map_add,map_smul,map_smul]; rfl
  constructor
  · rw [he,(hz v).1,mul_zero,add_zero]
  · rw [he,(hz v).2,mul_zero,zero_add]

/-- At every certified Fourier time the actual smooth forcing for each mixed
normal direction has a global correction on the sphere product. -/
theorem actual_normal_correction (N : ℕ) (hN : 0<N) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (he : EquivariantCorrections f) (A B : ℝ) (w : Angle) :
    let ht : 0<Fourier.parameter N := by unfold Fourier.parameter; positivity
    let G:=physicalForcing ht hf A B w
    ∃ (g : Torus → ℝ) (H : Petersen.Total → ℝ), ContMDiff torusModel 𝓘(ℝ) ∞ g ∧
      Fourier.angularMean (g ∘ angles)=0 ∧ Fourier.realCorrection (Fourier.parameter N) (g ∘ angles)= -G ∧
      ContMDiff totalModel 𝓘(ℝ) ∞ H ∧ (∀ z : Torus,H (meridian z.1 0,meridian z.2 0)=g z) ∧
      ∀ z : Torus,fderiv ℝ (fun p : Angle=>H (meridian z.1 p.1,meridian z.2 p.2)) 0=0 := by
  intro ht G
  exact normal_correction N hN he (physicalForcing_smooth ht hf A B w) (physicalForcing_represents ht hf A B w)

end Petersen.MixedHalfTurn
