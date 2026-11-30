import Petersen.FixedLatitudeMinimum
import Petersen.DirectionalJetRegularity

/-! # A single smooth representative of the varying-time reduced sectional curvature -/

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

/-- Coordinates, optimizing normal vectors and every directional jet are
smooth in the deformation parameters and in the flags. The planes themselves
use the Cheeger time at the point where the reduced curvature is evaluated. -/
structure TimedMinimum {t : A → ℝ} (ht : ∀ a,0<t a) (g : A → TotalMetric)
    (S : Orthogonal) (c s : ℝ) where
  value : SliceParameters A → ℝ
  optimizer : SliceParameters A → Normal
  radius : ℝ
  radius_pos : 0<radius
  value_smooth : ContDiff ℝ ∞ value
  optimizer_smooth : ContDiff ℝ ∞ optimizer
  optimizer_zero : optimizer (sliceCenter c s)=0
  realizes : ∀ᶠ a in 𝓝 (sliceCenter c s), optimizer a ∈ ball 0 radius ∧
    ∀ (F : Axes) (h : a.2.2.2.1^2+a.2.2.2.2^2=1), a.2.1=F.p → a.2.2.1=F.b →
      value a=sliceSectional (ht a.1) (g a.1) (F.rotation.trans S) h (optimizer a) ∧
      IsMinOn (sliceSectional (ht a.1) (g a.1) (F.rotation.trans S) h) (closedBall 0 radius) (optimizer a)

theorem timedMinimum_exists {t : A → ℝ} (ht : ∀ a,0<t a) (hs : ContDiff ℝ ∞ t) {g : A → TotalMetric}
    (hg : ChartsRegular g) (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric (ht 0)).inner p X Y)
    (S : Orthogonal) {c s : ℝ} (h : c^2+s^2=1) : Nonempty (TimedMinimum ht g S c s) := by
  let a₀ : SliceParameters A := sliceCenter c s
  obtain ⟨u,hu,he⟩ := timed_sectional_slice_field hg hs ht S h
  have htend : Tendsto (fun z : Normal => (a₀,z)) (𝓝 0) (𝓝 (a₀,0)) := (continuous_const.prodMk continuous_id).tendsto _
  have hsec : (fun z => u (a₀,z)) =ᶠ[𝓝 0] timeSec (ht 0) h := by
    filter_upwards [htend.eventually he] with z hz
    exact (hz originAxes h rfl rfl).trans (sectional_background (ht 0) hbg _ h z)
  have hH : (normalHessian u (a₀,0)).IsInvertible := by
    rw [normalHessian_eq_slice hu,(hsec.fderiv (𝕜:=ℝ)).fderiv_eq]
    exact sectional_hessian_invertible (ht 0) h
  have hstrict : ∀ᶠ z in 𝓝 (0:Normal), z≠0 → u (a₀,0)<u (a₀,z) := by
    filter_upwards [hsec,strict_near_zero (ht 0) h] with z he hz hn
    rw [show u (a₀,0)=_ from hsec.self_of_nhds,show u (a₀,z)=_ from he]
    change intrinsicTimeSlice (ht 0) h 0 / _ < intrinsicTimeSlice (ht 0) h z / _
    rw [intrinsicTimeSlice_zero,zero_div]
    exact div_pos (hz hn) (areaSq_pos _ _)
  have hmin : IsLocalMin (fun z => u (a₀,z)) 0 := by
    filter_upwards [hstrict] with z hz
    rcases eq_or_ne z 0 with rfl | hn
    · exact le_rfl
    · exact (hz hn).le
  obtain ⟨φ,hφ,hφ₀,hstat⟩ := FixedLatitude.smooth_stationary_representative hu a₀
    ((normalDifferential_eq hu _ _).trans hmin.fderiv_eq_zero) hH
  obtain ⟨η,r,hr,hη₀,hη,hm⟩ := minimum_of_slice_field (fun v R {_ _} h => sliceSectional (ht v) (g v) R h) S u hu he hH hstrict
  have hηt : Tendsto (fun a => (a,η a)) (𝓝 a₀) (𝓝 (a₀,0)) := by
    simpa only [id_eq,hη₀] using (continuousAt_id.prodMk hη.continuousAt).tendsto
  refine ⟨⟨fun a => u (a,φ a),φ,r,hr,hu.comp (contDiff_id.prodMk hφ),hφ,hφ₀,?_⟩⟩
  filter_upwards [hm,hηt.eventually hstat] with a ha heq
  have heφη : φ a=η a := heq.mp ((normalDifferential_eq hu _ _).trans
    (ha.2.1.isLocalMin (closedBall_mem_nhds_of_mem ha.1)).fderiv_eq_zero)
  rw [heφη]
  refine ⟨ha.1,fun F hc h₁ h₂ => ?_⟩
  obtain ⟨hv,hmin⟩ := ha.2.2 F hc h₁ h₂
  exact ⟨hv _ (ball_subset_closedBall ha.1),hmin⟩

variable {t : A → ℝ} {ht : ∀ a,0<t a} {g : A → TotalMetric} {S : Orthogonal} {c s : ℝ}

theorem TimedMinimum.jet_smooth (M : TimedMinimum ht g S c s) (n : ℕ) (v : SliceParameters A) :
    ContDiff ℝ ∞ (fun a => iteratedDeriv n (fun q : ℝ => M.value (a+q • v)) 0) :=
  contDiff_iff_contDiffAt.mpr (fun _ => directional_jet_smooth n M.value_smooth.contDiffAt v)

/-- Whenever the metric at a nearby parameter is again its own Cheeger
background, the minimizing normal coordinate vanishes on every valid flag. -/
theorem TimedMinimum.background_optimizer (M : TimedMinimum ht g S c s) :
    ∀ᶠ a in 𝓝 (sliceCenter c s), a.2∈validFlags →
      (∀ p X Y, (g a.1).inner p X Y=(Cheeger.totalMetric (ht a.1)).inner p X Y) →
      M.optimizer a=0 := by
  have hsmall : ∀ᶠ a in 𝓝 (sliceCenter c s), |M.optimizer a 0|<1 :=
    ((continuous_apply (0:Fin 4)).comp M.optimizer_smooth.continuous).abs.continuousAt.eventually_lt continuousAt_const (by change |M.optimizer (sliceCenter c s) 0|<1; rw [M.optimizer_zero]; norm_num)
  filter_upwards [M.realizes,hsmall] with a ha hsmall hv hbg
  obtain ⟨F,hp,hb,h⟩ := hv
  obtain ⟨_,hm⟩ := ha.2 F h hp.symm hb.symm
  let z := M.optimizer a
  have he (v : Normal) : sliceSectional (ht a.1) (g a.1) (F.rotation.trans S) h v=timeSec (ht a.1) h v :=
    sectional_background (g:=fun _ : ℝ => g a.1) _ hbg _ h v
  have hle : sliceSectional (ht a.1) (g a.1) (F.rotation.trans S) h z ≤ sliceSectional (ht a.1) (g a.1) (F.rotation.trans S) h 0 := hm (mem_closedBall_self M.radius_pos.le)
  rw [he,he] at hle
  change intrinsicTimeSlice (ht a.1) h z / _ ≤ intrinsicTimeSlice (ht a.1) h 0 / _ at hle
  rw [intrinsicTimeSlice_zero,zero_div] at hle
  by_contra hn
  have hz : 0<sliceEnergy a.2.2.2.1 a.2.2.2.2 z := by linarith only [sliceEnergy_coercive h z hsmall.le,normalSize_pos hn]
  have hpos : 0<min 1 ((t a.1)^3)*sliceEnergy a.2.2.2.1 a.2.2.2.2 z/2 := by have := ht a.1; positivity
  exact (div_pos (hpos.trans_le (intrinsicTimeSlice_comparison (ht a.1) h z).1) (areaSq_pos _ _)).not_ge hle

end Petersen.CompactPlanes
