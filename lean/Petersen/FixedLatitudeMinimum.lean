import Petersen.FixedLatitudeField
import Petersen.SmoothImplicitGerm

/-! # Moving the latitude coordinates to the actual stationary graph -/

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace Petersen.FixedLatitude
open Background BackgroundCurvature Background.LatitudeSlice CompactPlanes

/-- A globally smooth representative of the unique local stationary branch. -/
theorem smooth_stationary_representative {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {u : P × V → ℝ} (hu : ContDiff ℝ ∞ u) (p : P) (h₀ : normalDifferential u (p,0)=0)
    (hH : (normalHessian u (p,0)).IsInvertible) :
    ∃ φ : P → V, ContDiff ℝ ∞ φ ∧ φ p=0 ∧
      ∀ᶠ x in 𝓝 (p,(0:V)), normalDifferential u x=0 ↔ φ x.1=x.2 := by
  let D := normalDifferential u
  have hD : ContDiff ℝ ∞ D := (hu.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const
  let h := hD.contDiffAt (x:=(p,0))
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let η := h.implicitFunction hn hH
  have hη : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ η y := eventually_smooth_implicit hD (p,0) hH
  obtain ⟨φ,hφ,he⟩ := RotationExpansion.smooth_extension η p hη
  refine ⟨φ,hφ,he.self_of_nhds.trans (h.implicitFunction_apply_self hn hH),?_⟩
  filter_upwards [h.eventually_apply_eq_iff_implicitFunction hn hH,continuous_fst.continuousAt.tendsto.eventually he] with x hx hφx
  exact (show D x=0 ↔ η x.1=x.2 by simpa only [show D (p,0)=0 from h₀] using hx).trans (by rw [hφx])

variable {t a b : ℝ} {ht : 0<t} {h : a^2+b^2=1} {S : Orthogonal} {g : ℝ → TotalMetric}

/-- The unique smooth stationary branch in the field realizes the given
genuine moving sectional minimum on the actual flags reached by this chart. -/
theorem Field.stationary (H : Field ht h S g) (M : SectionalMinimum ht g S a b)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) :
    ∃ φ : Pair → Normal, ContDiff ℝ ∞ φ ∧ φ 0=0 ∧
      (∀ᶠ p in 𝓝 (0:Pair), normalDifferential H.value (p,φ p)=0) ∧
      (∀ᶠ v in 𝓝 (0:Normal), φ (0,v)=0) ∧
      (∀ᶠ p in 𝓝 (0:Pair), H.value (p,φ p)=M.value (p.1,H.flag p.2)) := by
  obtain ⟨hn,hz⟩ := H.background hbg
  have ho : ∀ᶠ v in 𝓝 (0:Normal), normalDifferential H.value (((0:ℝ),v),0)=0 := by
    have hl : Tendsto (fun v : Normal => (v,(0:Normal))) (𝓝 0) (𝓝 (0,0)) := (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [hz,hl.eventually hn.eventually_nhds] with v hv hmin
    rw [normalDifferential_eq H.value_smooth]
    apply IsLocalMin.fderiv_eq_zero
    have hzz : Tendsto (fun z : Normal => (v,z)) (𝓝 0) (𝓝 (v,0)) := (continuous_const.prodMk continuous_id).tendsto _
    change ∀ᶠ z in 𝓝 0, H.value ((0,v),0)≤H.value ((0,v),z)
    rw [hv]
    exact hzz.eventually hmin
  obtain ⟨φ,hφ,hφ₀,he⟩ := smooth_stationary_representative H.value_smooth 0 ho.self_of_nhds (H.hessian hbg)
  have hφt : Tendsto (fun p : Pair => (p,φ p)) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [id_eq,hφ₀] using (continuous_id.prodMk hφ.continuous).tendsto (0:Pair)
  have hv₀ : Tendsto (fun v : Normal => (((0:ℝ),v),(0:Normal))) (𝓝 0) (𝓝 (0,0)) :=
    ((continuous_const.prodMk continuous_id).prodMk continuous_const).tendsto _
  refine ⟨φ,hφ,hφ₀,(hφt.eventually he).mono (fun _ h => h.mpr rfl),?_,?_⟩
  · filter_upwards [hv₀.eventually he,ho] with v hx h₀
    exact hx.mp h₀
  let B := fun p : Pair => (p.1,H.flag p.2)
  have hB : Continuous B := continuous_fst.prodMk (H.flag_smooth.continuous.comp continuous_snd)
  have hB₀ : B 0=(0,centralFlag a b) := Prod.ext rfl H.flag_zero
  have htend : Tendsto B (𝓝 0) (𝓝 (0,centralFlag a b)) := hB₀ ▸ hB.tendsto 0
  let η := M.optimizer ∘ B
  have hη₀ : η 0=0 := (congrArg M.optimizer hB₀).trans M.optimizer_at_center
  have hη : ContinuousAt η 0 := (hB₀ ▸ M.optimizer_smooth.continuousAt).comp hB.continuousAt
  have hηt : Tendsto (fun p : Pair => (p,η p)) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [id_eq,hη₀] using (continuousAt_id.prodMk hη).tendsto
  filter_upwards [htend.eventually M.realizes,hηt.eventually he,hηt.eventually H.slice.eventually_nhds,
    continuous_snd.continuousAt.tendsto.eventually H.valid] with p hm hgraph hslice hg
  obtain ⟨F,hp,hb,hc⟩ := hg
  obtain ⟨hval,hmin⟩ := hm.2 F hc hp.symm hb.symm
  have hz : Tendsto (fun z : Normal => (p,z)) (𝓝 (η p)) (𝓝 (p,η p)) := (continuous_const.prodMk continuous_id).tendsto _
  have hactual : (fun z => H.value (p,z)) =ᶠ[𝓝 (η p)] sliceSectional ht (g p.1) (F.rotation.trans S) hc :=
    (hz.eventually hslice).mono (fun _ h => h F hc hp hb)
  have hmin' : IsLocalMin (fun z => H.value (p,z)) (η p) :=
    (hmin.isLocalMin (closedBall_mem_nhds_of_mem hm.1)).congr hactual.symm
  have hηe : φ p=η p := hgraph.mp ((normalDifferential_eq H.value_smooth _ _).trans hmin'.fderiv_eq_zero)
  rw [hηe]
  exact hactual.self_of_nhds.trans hval.symm

end Petersen.FixedLatitude
