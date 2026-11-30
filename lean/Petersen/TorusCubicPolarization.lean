import Petersen.PhysicalTorusRegularity
import Petersen.CubicPolarization

/-! # Homogeneity of the actual reduced cubic, jointly in all four amplitudes -/

noncomputable section
namespace Petersen.CompactPlanes
open MetricFamily BackgroundCurvature Background.LatitudeSlice Filter Topology AngularVariation
open scoped ContDiff

/-- A single multilinear form represents the reduced derivatives of every
amplitude ray through a fixed flag, including at the exceptional phases. -/
theorem flagJet_multilinear {t : ℝ} (ht : 0<t) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p, (f p).chi=0) (S : Orthogonal) {c s : ℝ}
    (h : c^2+s^2=1) (n : ℕ) : ∃ T : AmplitudeSpace [×n]→L[ℝ] ℝ,
      ∀ v, flagJet ht v hf S h n=T (fun _ => v) := by
  obtain ⟨g,_,_,he,hbg,hreg⟩ := amplitude_deformation ht hf hχ
  obtain ⟨M⟩ := timedMinimum_exists (t:=fun _ : AmplitudeSpace => t) (fun _ => ht) contDiff_const hreg hbg S h
  let k := centralFlag c s
  let m (w : AmplitudeSpace) := M.value (w,k)
  have hm : ContDiff ℝ ∞ m := M.value_smooth.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨iteratedFDeriv ℝ n m 0,fun v => ?_⟩
  let γ := fun q : ℝ => q • v
  obtain ⟨N,hN⟩ := M.recenter_phase.self_of_nhds h hbg γ
    (contDiffAt_id.smul contDiffAt_const) (zero_smul _ _) (.of_forall fun _ => rfl)
  rw [flagJet_eq ht v hf S h (he v) N n]
  change iteratedDeriv n (fun q => N.value (q,k)) 0=_
  simp_rw [hN]
  exact ray_derivative n (hm.contDiffAt.of_le (by exact_mod_cast le_top (a:=(n:ℕ∞)))) v

/-- In the physical angular frame the cubic Taylor coefficient is the third
derivative of the true sectional minimum multiplied by its background area. -/
def torusCubic {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (x : Angle) := torusJet ht v hf 3 x/(6*(1+2*t))

theorem torusCubic_smooth {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) : ContDiff ℝ ∞ (torusCubic ht v hf) := by
  have H := (torusJet_smooth ht v hf hχ 3).comp (contDiff_const (c:=(0:ℝ)) |>.prodMk (contDiff_id (E:=Angle)))
  simp only [Function.comp_def,Real.exp_zero,mul_one] at H
  exact H.div_const _

theorem torusCubic_periodic {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) :
    (∀ y,Function.Periodic (fun x => torusCubic ht v hf (x,y)) Fourier.period) ∧
    (∀ x,Function.Periodic (fun y => torusCubic ht v hf (x,y)) Fourier.period) :=
  ⟨fun y x => congrArg (·/(6*(1+2*t))) ((torusJet_periodic ht v hf 3).1 y x),
   fun x y => congrArg (·/(6*(1+2*t))) ((torusJet_periodic ht v hf 3).2 x y)⟩

theorem torusCubic_trilinear {t : ℝ} (ht : 0<t) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (x : Angle) :
    ∃ T : AmplitudeSpace →ₗ[ℝ] AmplitudeSpace →ₗ[ℝ] AmplitudeSpace →ₗ[ℝ] ℝ,
      ∀ v, torusCubic ht v hf x=T v v v := by
  obtain ⟨T,hT⟩ := flagJet_multilinear ht hf hχ (HorizontalAxis.longitude x.1) (Real.cos_sq_add_sin_sq (x.2-x.1)) 3
  refine ⟨(6*(1+2*t))⁻¹ • CubicSelection.trilinear T,fun v => ?_⟩
  unfold torusCubic torusJet
  rw [hT]
  simp [CubicSelection.trilinear_diag,div_eq_mul_inv,mul_comm]

end Petersen.CompactPlanes
