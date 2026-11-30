import Petersen.FixedLatitudeCoordinates
import Petersen.ReducedSectionalPositivity
import Petersen.NormalCoordinateRank

/-! # Smooth latitude coordinates for the sectional curvature of fixed-base planes -/

noncomputable section
open Filter Topology Matrix Submodule Set Metric
open scoped Matrix ContDiff
namespace Petersen.FixedLatitude
open Background BackgroundCurvature Background.LatitudeSlice CompactPlanes
abbrev Pair := ℝ × Normal

/-- An exact smooth description of a fixed-base plane graph inside the full
family of latitude slices. The flags it uses are always geometrically valid
near the central plane. -/
structure Field {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (S : Orthogonal) (g : ℝ → TotalMetric) where
  flag : Normal → SliceFlags
  normal : Normal → Normal
  value : Pair × Normal → ℝ
  flag_smooth : ContDiff ℝ ∞ flag
  normal_smooth : ContDiff ℝ ∞ normal
  value_smooth : ContDiff ℝ ∞ value
  flag_zero : flag 0=centralFlag a b
  normal_zero : normal 0=0
  valid : ∀ᶠ v in 𝓝 0, flag v∈validFlags
  fixed : ∀ᶠ p in 𝓝 (0:Pair), value (p,normal p.2)=sectional (g p.1) (plane S h p.2)
  slice : ∀ᶠ x in 𝓝 ((0:Pair),(0:Normal)), ∀ (F : Axes) (hc : (flag x.1.2).2.2.1^2+(flag x.1.2).2.2.2^2=1),
    F.p=(flag x.1.2).1 → F.b=(flag x.1.2).2.1 → value x=sliceSectional ht (g x.1.1) (F.rotation.trans S) hc x.2

theorem field_exists {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (S : Orthogonal) {g : ℝ → TotalMetric}
    (hg : ChartsRegular g) : Nonempty (Field ht h S g) := by
  obtain ⟨d,k,hd,hd₀,hk,hk₀,hcoords⟩ := coordinates ht h S
  let f := fun v : Normal => ((![1,0,0]:Vec),d v,(k v).1,(k v).2.1)
  let n := fun v : Normal => (k v).2.2
  have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk (hd.prodMk (hk.fst.prodMk hk.snd.fst))
  have hn : ContDiff ℝ ∞ n := hk.snd.snd
  have hf₀ : f 0=centralFlag a b := by simp [f,hd₀,hk₀,centralFlag]
  have hn₀ : n 0=0 := by simp [n,hk₀]
  obtain ⟨u,hu,he⟩ := sectional_slice_field hg ht S h
  let ψ := fun x : Pair × Normal => ((x.1.1,f x.1.2),x.2)
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_fst.fst.prodMk (hf.comp contDiff_fst.snd)).prodMk contDiff_snd
  have hψ₀ : ψ (0,0)=(sliceCenter a b,0) := by change ((0,f 0),0)=_; rw [hf₀]; rfl
  have hslice := (hψ₀ ▸ hψ.continuous.tendsto (0,0) : Tendsto ψ _ (𝓝 (sliceCenter a b,0))).eventually he
  have hpair : Tendsto (fun p : Pair => (p,n p.2)) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [Function.comp_apply,Prod.snd_zero,hn₀,id_eq] using (continuous_id.prodMk (hn.continuous.comp continuous_snd)).tendsto (0:Pair)
  refine ⟨⟨f,n,u ∘ ψ,hf,hn,hu.comp hψ,hf₀,hn₀,?_,?_,?_⟩⟩
  · filter_upwards [hcoords] with v hv
    obtain ⟨F,hp,hb,hc,_⟩ := hv
    exact ⟨F,hp,hb,hc⟩
  · filter_upwards [hpair.eventually hslice,continuous_snd.continuousAt.tendsto.eventually hcoords] with p hq hp
    obtain ⟨F,hFp,hFb,hc,_,hsec⟩ := hp
    exact (hq F hc hFp.symm hFb.symm).trans (hsec _).symm
  · filter_upwards [hslice] with x hx F hc hFp hFb
    exact hx F hc hFp.symm hFb.symm

variable {t a b : ℝ} {ht : 0<t} {h : a^2+b^2=1} {S : Orthogonal} {g : ℝ → TotalMetric}

/-- The background is nonnegative throughout the chart, and vanishes along
the section of valid flags with zero normal coordinate. -/
theorem Field.background (H : Field ht h S g)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) :
    (∀ᶠ x in 𝓝 ((0:Normal),(0:Normal)), 0≤H.value ((0,x.1),x.2)) ∧
    (∀ᶠ v in 𝓝 (0:Normal), H.value ((0,v),0)=0) := by
  have htend : Tendsto (fun x : Normal × Normal => (((0:ℝ),x.1),x.2)) (𝓝 (0,0)) (𝓝 (0,0)) :=
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).tendsto _
  have hnear := htend.eventually H.slice
  constructor
  · filter_upwards [hnear,continuous_fst.continuousAt.tendsto.eventually H.valid] with x hx hv
    obtain ⟨F,hp,hb,hc⟩ := hv
    rw [hx F hc hp hb,sectional_background ht hbg]
    exact div_nonneg (BackgroundTime.intrinsic_nonneg ht _ _ _) (areaSq_pos _ _).le
  · have hl : Tendsto (fun v : Normal => (v,(0:Normal))) (𝓝 0) (𝓝 (0,0)) := (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [hl.eventually hnear,H.valid] with v hv ⟨F,hp,hb,hc⟩
    rw [hv F hc hp hb,sectional_background ht hbg]
    change intrinsicTimeSlice ht hc 0 / _=0
    rw [intrinsicTimeSlice_zero,zero_div]

theorem Field.hessian (H : Field ht h S g)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) :
    (normalHessian H.value (0,0)).IsInvertible := by
  have htend : Tendsto (fun z : Normal => ((0:Pair),z)) (𝓝 0) (𝓝 (0,0)) := (continuous_const.prodMk continuous_id).tendsto _
  have he : (fun z => H.value (0,z)) =ᶠ[𝓝 0] timeSec ht h := by
    filter_upwards [htend.eventually H.slice] with z hz
    change (∀ (F : Axes) (hc : (H.flag 0).2.2.1^2+(H.flag 0).2.2.2^2=1), F.p=(H.flag 0).1 → F.b=(H.flag 0).2.1 → H.value (0,z)=sliceSectional ht (g 0) (F.rotation.trans S) hc z) at hz
    rw [H.flag_zero] at hz
    exact (hz originAxes h rfl rfl).trans (sectional_background ht hbg _ h z)
  rw [normalHessian_eq_slice H.value_smooth,(he.fderiv (𝕜:=ℝ)).fderiv_eq]
  exact sectional_hessian_invertible ht h

theorem Field.normal_rank (H : Field ht h S g)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hH : Function.Injective (fderiv ℝ (fderiv ℝ (fun v => sectional (g 0) (plane S h v))) 0)) :
    (fderiv ℝ H.normal 0).IsInvertible := by
  let u := fun x : Normal × Normal => H.value ((0,x.1),x.2)
  have hu : ContDiff ℝ ∞ u := H.value_smooth.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  obtain ⟨hn,hz⟩ := H.background hbg
  have hl : Tendsto (fun v : Normal => (v,(0:Normal))) (𝓝 0) (𝓝 (0,0)) := (continuous_id.prodMk continuous_const).tendsto _
  have hgrad : ∀ᶠ v in 𝓝 0, fderiv ℝ u (v,0)=0 := by
    filter_upwards [hz,hl.eventually hn.eventually_nhds] with v hv hm
    exact (show IsLocalMin u (v,0) from by change ∀ᶠ x in 𝓝 (v,0), H.value ((0,v),0) ≤ _; rwa [hv]).fderiv_eq_zero
  have htime : Tendsto (fun v : Normal => ((0:ℝ),v)) (𝓝 0) (𝓝 (0:Pair)) := (continuous_const.prodMk continuous_id).tendsto _
  have he : (fun v => u (id v,H.normal v)) =ᶠ[𝓝 0] fun v => sectional (g 0) (plane S h v) := htime.eventually H.fixed
  have hi := transverse_normal_rank (u:=u) (b:=id) hu.contDiffAt contDiffAt_id H.normal_smooth.contDiffAt H.normal_zero hgrad
    (by
      have hh := (he.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
      exact hh.symm ▸ hH)
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi,(LinearMap.injective_iff_surjective (f:= (fderiv ℝ H.normal 0).toLinearMap)).mp hi⟩).toContinuousLinearEquiv,rfl⟩

end Petersen.FixedLatitude
