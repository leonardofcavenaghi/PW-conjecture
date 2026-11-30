import Petersen.CubicSectionalOperator
import Petersen.SectionalMinimumGerm
import Petersen.NearbySectionalMinimum

/-! # The Fourier correction on the true reduced sectional curvature at every flat flag -/

noncomputable section
namespace Petersen.MetricFamily
open Background BackgroundCurvature Background.LatitudeSlice CompactPlanes DiagonalAxes AngularChart
open Filter Topology Metric Perturbation
open scoped ContDiff Matrix

/-- Changing only χ preserves the reduced quadratic coefficient. The change
in the reduced cubic is the torus operator times the axis factor and the
inverse background frame area. The local minima may be selected independently
with different normal radii. The identity includes the exceptional phases. -/
theorem cubic_reduced_variation {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) {g₁ g₀ : ℝ → TotalMetric}
    (h₁ : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g₁ q).inner p X Y=assembled ht (amplitudes v) f q p X Y)
    (h₀ : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g₀ q).inner p X Y=assembled ht (amplitudes v) (withChi f (fun _ => 0)) q p X Y)
    (F : Background.LatitudeSlice.Axes) {c s : ℝ} (h : c^2+s^2=1)
    (M₁ : SectionalMinimum ht g₁ F.rotation c s) (M₀ : SectionalMinimum ht g₀ F.rotation c s) :
    let hb := rotated_equatorial F (center_equatorial h)
    let k := centralFlag c s
    partialTime 2 M₁.value (0,k)=partialTime 2 M₀.value (0,k) ∧
      partialTime 3 M₁.value (0,k)/6-partialTime 3 M₀.value (0,k)/6 =
        (1+2*t)*(ez ⬝ᵥ F.linear ez)^2*Fourier.realCorrection t (chiAngles hb f) 0 := by
  obtain ⟨g,_,_,hr,hbg,_,he⟩ := cubic_correction_family ht v hf
  obtain ⟨M⟩ := timedMinimum_exists (t:=fun _ : ℝ × ℝ => t) (fun _ => ht) contDiff_const hr hbg F.rotation h
  let k := centralFlag c s
  let m (u : ℝ × ℝ) := M.value (u,k)
  have hsm : ContDiff ℝ ∞ m := M.value_smooth.comp (contDiff_id.prodMk contDiff_const)
  let p₁ (q : ℝ) := (q,q^3)
  let p₀ (q : ℝ) := (q,(0:ℝ))
  have hrec := M.recenter_phase.self_of_nhds h hbg
  obtain ⟨N₁,e₁⟩ := hrec p₁ (contDiffAt_id.prodMk (contDiffAt_id.pow 3))
    (by simp [p₁]) (Eventually.of_forall fun _ => rfl)
  obtain ⟨N₀,e₀⟩ := hrec p₀ (contDiffAt_id.prodMk contDiffAt_const) rfl (Eventually.of_forall fun _ => rfl)
  have hm₁ := M₁.central_germ h N₁ (by
    filter_upwards [h₁,he] with q hq he p X Y using (hq p X Y).trans (he p X Y).1.symm)
  have hm₀ := M₀.central_germ h N₀ (by
    filter_upwards [h₀,he] with q hq he p X Y using (hq p X Y).trans (he p X Y).2.symm)
  have eq₁ : (fun q => M₁.value (q,k)) =ᶠ[𝓝 0] fun q => m (p₁ q) :=
    hm₁.trans (Eventually.of_forall fun q => e₁ q k)
  have eq₀ : (fun q => M₀.value (q,k)) =ᶠ[𝓝 0] fun q => m (p₀ q) :=
    hm₀.trans (Eventually.of_forall fun q => e₀ q k)
  let R := originAxes.rotation.trans F.rotation
  let K := fun r : ℝ => sliceSectional ht (g (0,r)) R h 0
  have hK := FixedLatitude.cubic_sectional_deriv hr ht hbg v hf he F h
  have hP : Tendsto (fun r : ℝ => (((0:ℝ),r),k)) (𝓝 0) (𝓝 (sliceCenter c s)) :=
    ((continuous_const.prodMk continuous_id).prodMk continuous_const).tendsto 0
  have ev := hP.eventually M.realizes
  have hle : ∀ᶠ r : ℝ in 𝓝 0, m (0,r)≤K r := by
    filter_upwards [ev] with r hr
    obtain ⟨e,hm⟩ := hr.2 originAxes h rfl rfl
    exact e.le.trans (hm (mem_closedBall_self M.radius_pos.le))
  have hcenter : m (0,0)=K 0 := by
    have e := ((ev.self_of_nhds).2 originAxes h rfl rfl).1
    change M.value (sliceCenter c s)=sliceSectional ht (g 0) R h (M.optimizer (sliceCenter c s)) at e
    rw [M.optimizer_zero] at e
    exact e
  have hmin : IsLocalMin (fun r : ℝ => K r-m (0,r)) 0 := by
    filter_upwards [hle] with r hr
    simpa only [hcenter,sub_self,sub_nonneg] using hr
  have hd := hmin.deriv_eq_zero
  have hdiff : DifferentiableAt ℝ (fun r : ℝ => m (0,r)) 0 :=
    (hsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0
  change deriv (K-(fun r : ℝ => m (0,r))) 0=0 at hd
  rw [deriv_sub hK.differentiableAt hdiff,sub_eq_zero] at hd
  have hj := cubic_path_jet (hsm.contDiffAt.of_le (by decide))
  change iteratedDeriv 2 (fun q => M₁.value (q,k)) 0=_ ∧
    iteratedDeriv 3 (fun q => M₁.value (q,k)) 0/6-iteratedDeriv 3 (fun q => M₀.value (q,k)) 0/6=_
  rw [eq₁.iteratedDeriv_eq 2,eq₁.iteratedDeriv_eq 3,eq₀.iteratedDeriv_eq 3]
  exact ⟨hj.2.1.trans (eq₀.iteratedDeriv_eq 2).symm,hj.2.2.trans (hd.symm.trans hK.deriv)⟩

end Petersen.MetricFamily
