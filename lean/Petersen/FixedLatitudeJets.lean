import Petersen.FixedLatitudeMinimum
import Petersen.LocalTransverseJets

/-! # Reduced sectional jets on the two geometric slices -/

noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace Petersen.FixedLatitude
open Background BackgroundCurvature Background.LatitudeSlice CompactPlanes

/-- The differential of a flag function vanishes after pullback by every
smooth family through the central flag taking valid values nearby. -/
def CriticalOnFlags (Q : SliceFlags → ℝ) (k : SliceFlags) : Prop :=
  ∀ (a : Normal → SliceFlags), ContDiffAt ℝ ∞ a 0 → a 0=k →
    (∀ᶠ z in 𝓝 0,a z∈validFlags) → fderiv ℝ (fun z => Q (a z)/2) 0=0

theorem criticalOnFlags_of_min {Q : SliceFlags → ℝ} {k : SliceFlags}
    (hm : ∀ᶠ x in 𝓝 k, x∈validFlags → Q k≤Q x) : CriticalOnFlags Q k := by
  intro a ha ha₀ hv
  have ht : Tendsto a (𝓝 0) (𝓝 k) := ha₀ ▸ ha.continuousAt.tendsto
  apply IsLocalMin.fderiv_eq_zero
  filter_upwards [ht.eventually hm,hv] with z hz hv
  change Q (a 0)/2 ≤ Q (a z)/2
  rw [ha₀]
  exact div_le_div_of_nonneg_right (hz hv) (by norm_num)

/-- The reduced quadratic coefficient of the genuine fixed-base plane chart
equals that of the genuine moving latitude chart. The cubic coefficients
also agree at a local minimum of the quadratic coefficient on valid flags.
All metrics and curvature values in the conclusion are intrinsic. -/
theorem sectional_stationary_jets_critical {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (S : Orthogonal)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g) (M : SectionalMinimum ht g S a b)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hfirst : ∀ᶠ f in 𝓝 (centralFlag a b), f∈validFlags → partialTime 1 M.value (0,f)=0)
    (hH : Function.Injective (fderiv ℝ (fderiv ℝ (fun v => sectional (g 0) (plane S h v))) 0))
    {φ : ℝ → Normal} (hφ : ContDiffAt ℝ 4 φ 0) (hφ₀ : φ 0=0)
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential (fun p : Pair => sectional (g p.1) (plane S h p.2)) (s,φ s)=0) :
    let v := fun s => sectional (g s) (plane S h (φ s))
    iteratedDeriv 2 v 0=partialTime 2 M.value (0,centralFlag a b) ∧
      (CriticalOnFlags (fun f => partialTime 2 M.value (0,f)) (centralFlag a b) →
        iteratedDeriv 3 v 0=partialTime 3 M.value (0,centralFlag a b)) := by
  obtain ⟨H⟩ := field_exists ht h S hg
  obtain ⟨η,hη,hη₀,hstation,he₀,hvalue⟩ := H.stationary M hbg
  let U := fun x : Pair × Normal => H.value (x.1,η x.1+x.2)
  let K := fun p : Pair => H.normal p.2-η p
  let m := fun p : Pair => U (p,0)
  have hU : ContDiff ℝ ∞ U := H.value_smooth.comp (contDiff_fst.prodMk ((hη.comp contDiff_fst).add contDiff_snd))
  have hK : ContDiff ℝ ∞ K := (H.normal_smooth.comp contDiff_snd).sub hη
  have hK₀ : K (0,0)=0 := by change H.normal 0-η 0=0; rw [H.normal_zero,hη₀,sub_zero]
  have hKslice : (fun v : Normal => K (0,v)) =ᶠ[𝓝 0] H.normal :=
    he₀.mono (fun v hv => by simp only [K,hv,sub_zero])
  have hT : (fderiv ℝ K (0,0) ∘L ContinuousLinearMap.inr ℝ ℝ Normal).IsInvertible := by
    have hd := ((hK.differentiable (by simp) (0,0)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right (0:ℝ) (0:Normal))).fderiv
    rw [←hd]
    change (fderiv ℝ (fun v => K (0,v)) 0).IsInvertible
    rw [hKslice.fderiv_eq]
    exact H.normal_rank hbg hH
  have hstat : ∀ᶠ p in 𝓝 (0:Pair), normalDifferential U (p,0)=0 := by
    filter_upwards [hstation] with p hp
    rw [normalDifferential_eq hU,normalDifferential_eq H.value_smooth] at *
    have hh : ContDiff ℝ ∞ (fun w => H.value (p,w)) := H.value_smooth.comp (contDiff_const.prodMk contDiff_id)
    have hd := (hh.differentiable (by simp) (η p+0)).hasFDerivAt.comp
      (0:Normal) ((hasFDerivAt_id (0:Normal)).const_add (η p))
    change fderiv ℝ (fun z => H.value (p,η p+z)) 0=0
    simpa only [Function.comp_def,id_eq,add_zero,hp,ContinuousLinearMap.zero_comp] using hd.fderiv
  let L := fun p : Pair => sectional (g p.1) (plane S h p.2)
  have hL : (fun p => U (p,K p)) =ᶠ[𝓝 (0,0)] L :=
    H.fixed.mono (fun p hp => by simpa only [U,K,add_sub_cancel] using hp)
  have hv : m =ᶠ[𝓝 (0,0)] fun p => M.value (p.1,H.flag p.2) :=
    hvalue.mono (fun p hp => by simpa only [m,U,add_zero] using hp)
  have hm (n : ℕ) : ∀ᶠ v in 𝓝 (0:Normal), partialTime n m (0,v)=partialTime n M.value (0,H.flag v) :=
    partialTime_germ hv n
  have hflag : Tendsto H.flag (𝓝 0) (𝓝 (centralFlag a b)) := H.flag_zero ▸ H.flag_smooth.continuous.tendsto 0
  have h0 : ∀ᶠ v in 𝓝 (0:Normal), U ((0,v),0)=0 ∧ partialTime 1 m (0,v)=0 := by
    filter_upwards [he₀,(H.background hbg).2,hm 1,hflag.eventually hfirst,H.valid] with v hηv hHv hmv h1 hvalid
    exact ⟨by simpa [U,hηv] using hHv,hmv.trans (h1 hvalid)⟩
  have hH' : Function.Injective (normalHessian L (0,0)) := by
    have hcomp : ContDiff ℝ ∞ (fun p => U (p,K p)) := hU.comp (contDiff_id.prodMk hK)
    have htend : Tendsto (fun v : Normal => ((0:ℝ),v)) (𝓝 0) (𝓝 (0,0)) := (continuous_const.prodMk continuous_id).tendsto _
    have he : (fun v : Normal => U ((0,v),K (0,v))) =ᶠ[𝓝 0] fun v => sectional (g 0) (plane S h v) := htend.eventually hL
    rw [←normalHessian_germ hL,normalHessian_eq_slice hcomp,(he.fderiv (𝕜:=ℝ)).fderiv_eq]
    exact hH
  have hres := transverse_centered_jets_critical hU hK hK₀ hT hstat h0 hL hφ hφ₀ hs hH'
  have hval (n : ℕ) : partialTime n m (0,0)=partialTime n M.value (0,centralFlag a b) :=
    (hm n).self_of_nhds.trans (congrArg (fun f => partialTime n M.value (0,f)) H.flag_zero)
  dsimp only
  refine ⟨hres.1.trans (hval 2),fun hmin => (hres.2 ?_).trans (hval 3)⟩
  have he : (fun v : Normal => partialTime 2 m (0,v)/2) =ᶠ[𝓝 0] fun v => partialTime 2 M.value (0,H.flag v)/2 :=
    (hm 2).mono (fun _ hx => congrArg (·/2) hx)
  exact he.fderiv_eq.trans (hmin H.flag H.flag_smooth.contDiffAt H.flag_zero H.valid)

theorem sectional_stationary_jets {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (S : Orthogonal)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g) (M : SectionalMinimum ht g S a b)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hfirst : ∀ᶠ f in 𝓝 (centralFlag a b), f∈validFlags → partialTime 1 M.value (0,f)=0)
    (hH : Function.Injective (fderiv ℝ (fderiv ℝ (fun v => sectional (g 0) (plane S h v))) 0))
    {φ : ℝ → Normal} (hφ : ContDiffAt ℝ 4 φ 0) (hφ₀ : φ 0=0)
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential (fun p : Pair => sectional (g p.1) (plane S h p.2)) (s,φ s)=0) :
    let v := fun s => sectional (g s) (plane S h (φ s))
    iteratedDeriv 2 v 0=partialTime 2 M.value (0,centralFlag a b) ∧
      ((∀ᶠ f in 𝓝 (centralFlag a b), f∈validFlags →
        partialTime 2 M.value (0,centralFlag a b)≤partialTime 2 M.value (0,f)) →
        iteratedDeriv 3 v 0=partialTime 3 M.value (0,centralFlag a b)) := by
  have hres := sectional_stationary_jets_critical ht h S hg M hbg hfirst hH hφ hφ₀ hs
  exact ⟨hres.1,fun hmin => hres.2 (criticalOnFlags_of_min hmin)⟩

end Petersen.FixedLatitude
