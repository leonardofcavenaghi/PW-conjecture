import Petersen.PhysicalTorusJets

/-! # Smooth reduced jets on arbitrary parametrized families of physical flat flags -/

noncomputable section
open Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily

/-- Each physical reduced jet has a smooth extension to ambient flag coordinates
in a neighborhood of every flag. The two varying axes are expressed relative
to the central frame. -/
theorem flagJet_representative {t c s : ℝ} (ht : 0<t) (v : AmplitudeSpace)
    {f : Petersen.Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f)
    (S : Orthogonal) (hc : c^2+s^2=1) (n : ℕ) :
    ∃ H : SliceFlags → ℝ, ContDiff ℝ ∞ H ∧
      ∀ᶠ k in 𝓝 (centralFlag c s), ∀ F : Axes, F.p=k.1 → F.b=k.2.1 →
        ∀ h : k.2.2.1^2+k.2.2.2^2=1, flagJet ht v hf (F.rotation.trans S) h n=H k := by
  obtain ⟨g,b,hsub,he,hbg,hreg⟩ := smooth_deformation ht (amplitudes v) hf
  have htime : ∀ _ : ℝ,0<t := fun _ => ht
  obtain ⟨M⟩ := timedMinimum_exists (t:=fun _ : ℝ => t) htime contDiff_const hreg hbg S hc
  let K := fun k : SliceFlags => ((0:ℝ),k)
  let W : SliceParameters ℝ := (1,0)
  let H := fun k => iteratedDeriv n (fun q : ℝ => M.value (K k+q • W)) 0
  have hK : ContDiff ℝ ∞ K := contDiff_const.prodMk contDiff_id
  have hKt : Tendsto K (𝓝 (centralFlag c s)) (𝓝 (sliceCenter c s)) := hK.continuous.tendsto _
  refine ⟨H,(M.jet_smooth n W).comp hK,?_⟩
  filter_upwards [hKt.eventually M.recenter_flags] with k hk F hp hb h
  obtain ⟨N,hN⟩ := hk F h hp.symm hb.symm hbg id contDiffAt_id rfl (.of_forall (fun _ => rfl))
  refine (flagJet_eq ht v hf _ h he N n).trans ?_
  change iteratedDeriv n (fun q => N.value (q,centralFlag k.2.2.1 k.2.2.2)) 0=_
  congr 1
  funext q
  rw [hN]
  simp [K,W,rotateFlags,centralFlag,north,F.linear_p,F.linear_b,hp,hb]

/-- All nearby valid flags in any given sectional chart compute the jets
of their own centered minimizers. -/
theorem SectionalMinimum.nearby_flagJets {t c s : ℝ} (ht : 0<t) (v : AmplitudeSpace)
    {f : Petersen.Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f)
    {S : Orthogonal} (h : c^2+s^2=1) {g : ℝ → TotalMetric} (hg : ChartsRegular g)
    (he : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y=assembled ht (amplitudes v) f q p X Y)
    (M : SectionalMinimum ht g S c s) (n : ℕ) :
    ∀ᶠ k in 𝓝 (centralFlag c s), ∀ F : Axes, F.p=k.1 → F.b=k.2.1 →
      ∀ h : k.2.2.1^2+k.2.2.2^2=1, flagJet ht v hf (F.rotation.trans S) h n=partialTime n M.value (0,k) := by
  have hbg (p X Y) : (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y :=
    (he.self_of_nhds p X Y).trans (assembled_zero ht _ _ p X Y)
  obtain ⟨T⟩ := timedMinimum_exists (t:=fun _ : ℝ => t) (fun _ => ht) contDiff_const hg hbg S h
  obtain ⟨N,hN⟩ := T.recenter_phase.self_of_nhds h hbg id contDiffAt_id rfl (.of_forall (fun _ => rfl))
  have hK : Tendsto (fun k : SliceFlags => ((0:ℝ),k)) (𝓝 (centralFlag c s)) (𝓝 (sliceCenter c s)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [hK.eventually T.recenter_flags,N.jet_germ M (.of_forall (fun _ _ _ _ => rfl))] with k hk hequiv F hp hb hc
  obtain ⟨N',hN'⟩ := hk F hc hp.symm hb.symm hbg id contDiffAt_id rfl (.of_forall (fun _ => rfl))
  refine (flagJet_eq ht v hf _ hc he N' n).trans (Eq.trans ?_ ((hequiv ⟨F,hp,hb,hc⟩).iteratedDeriv_eq n))
  change iteratedDeriv n (fun q => N'.value (q,centralFlag k.2.2.1 k.2.2.2)) 0=iteratedDeriv n (fun q => N.value (q,k)) 0
  congr 1
  funext q
  rw [hN',hN]
  simp [rotateFlags,centralFlag,north,F.linear_p,F.linear_b,hp,hb]

private def inverseLinear (S : Axes) : Vec →L[ℝ] Vec :=
  (LinearEquiv.ofBijective S.linear S.linear_bijective).symm.toLinearMap.toContinuousLinearMap

private theorem linear_inverseLinear (S : Axes) (x : Vec) : S.linear (inverseLinear S x)=x :=
  (LinearEquiv.ofBijective S.linear S.linear_bijective).apply_symm_apply x

private def relativeAxes (S F : Axes) : Axes :=
  ⟨inverseLinear S F.p,inverseLinear S F.b,by
    change inverseLinear S F.p ⬝ᵥ inverseLinear S F.p=1
    rw [← S.preserves_dot,linear_inverseLinear]; exact F.p_unit,by
    change inverseLinear S F.b ⬝ᵥ inverseLinear S F.b=1
    rw [← S.preserves_dot,linear_inverseLinear]; exact F.b_unit,by
    rw [← S.preserves_dot,linear_inverseLinear,linear_inverseLinear]; exact F.perp⟩

private theorem relativeAxes_compose (S F : Axes) : composeAxes S (relativeAxes S F)=F := by
  have hp : (composeAxes S (relativeAxes S F)).p=F.p := linear_inverseLinear _ _
  have hb : (composeAxes S (relativeAxes S F)).b=F.b := linear_inverseLinear _ _
  generalize he : composeAxes S (relativeAxes S F)=G at hp hb ⊢
  cases G; cases F; simp_all

/-- Smooth physical axes and unit-circle phase coordinates give smooth actual
sectional curvature jets, through every orientation and relative phase. -/
theorem flagJet_axes_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → Perturbation.CorrectionValues}
    (hf : SmoothCorrections f) (n : ℕ) (F : Z → Axes)
    (hp : ContDiff ℝ ∞ (fun z => (F z).p)) (hb : ContDiff ℝ ∞ (fun z => (F z).b))
    {c s : Z → ℝ} (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) (h : ∀ z,(c z)^2+(s z)^2=1) :
    ContDiff ℝ ∞ (fun z => flagJet ht v hf (F z).rotation (h z) n) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z₀
  let S := F z₀
  let G := fun z => relativeAxes S (F z)
  let K := fun z => ((G z).p,(G z).b,c z,s z)
  have hK : ContDiff ℝ ∞ K :=
    ((inverseLinear S).contDiff.comp hp).prodMk (((inverseLinear S).contDiff.comp hb).prodMk (hc.prodMk hs))
  have h₁ : (G z₀).p=![1,0,0] := S.linear_bijective.1 ((linear_inverseLinear S _).trans S.linear_p.symm)
  have h₂ : (G z₀).b=north := S.linear_bijective.1 ((linear_inverseLinear S _).trans S.linear_b.symm)
  have hK₀ : K z₀=centralFlag (c z₀) (s z₀) := by simp [K,centralFlag,h₁,h₂]
  have hKt : Tendsto K (𝓝 z₀) (𝓝 (centralFlag (c z₀) (s z₀))) := hK₀ ▸ hK.continuous.tendsto _
  obtain ⟨H,hH,he⟩ := flagJet_representative ht v hf S.rotation (h z₀) n
  apply (hH.comp hK).contDiffAt.congr_of_eventuallyEq
  filter_upwards [hKt.eventually he] with z hz
  have hS : (G z).rotation.trans S.rotation=(F z).rotation :=
    (composeAxes_rotation S (G z)).symm.trans (congrArg Axes.rotation (relativeAxes_compose S (F z)))
  simpa only [hS] using hz (G z) rfl rfl (h z)

end Petersen.CompactPlanes
