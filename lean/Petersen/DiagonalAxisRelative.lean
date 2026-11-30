import Petersen.DiagonalAxisGrowth

/-! # The actual relative-angle expression for the quadratic numerator -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart Filter Topology Metric Set
open scoped Matrix ContDiff
local notation "T" => Background.Total

theorem nested_minima {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    (K : ℝ × V → ℝ) (hc : Continuous K) (hstrict : ∀ v : V,v≠0 → K (0,0)<K (0,v))
    {r R : ℝ} (hr : 0<r) (hR : r≤R) :
    ∀ᶠ q in 𝓝 (0:ℝ), sInf ((fun v=>K (q,v)) '' closedBall 0 r)=sInf ((fun v=>K (q,v)) '' closedBall 0 R) := by
  let C := closedBall (0:V) R \ ball 0 r
  have hC : IsCompact C := (isCompact_closedBall _ _).diff isOpen_ball
  have hgap : ∀ᶠ q in 𝓝 (0:ℝ),∀ v∈C,K (q,0)<K (q,v) := by
    apply hC.eventually_forall_of_forall_eventually
    intro v hv
    apply (isOpen_lt (hc.comp (continuous_fst.prodMk continuous_const)) hc).mem_nhds
    exact hstrict v (fun he=>hv.2 (he ▸ mem_ball_self hr))
  filter_upwards [hgap] with q hq
  have hsmall : (0:V)∈closedBall 0 r := mem_closedBall_self hr.le
  obtain ⟨v,hv,hm⟩ := (isCompact_closedBall (0:V) r).exists_isMinOn ⟨0,hsmall⟩ (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
  have least (s : ℝ) (hv : v∈closedBall 0 s) (hm : ∀ w∈closedBall 0 s,K (q,v)≤K (q,w)) :
      sInf ((fun w=>K (q,w)) '' closedBall 0 s)=K (q,v) := by
    apply IsLeast.csInf_eq
    exact ⟨⟨v,hv,rfl⟩,fun x ⟨w,hw,he⟩=>he ▸ hm w hw⟩
  rw [least r hv (fun _ h=>hm h),least R (closedBall_subset_closedBall hR hv)]
  intro w hw
  by_cases h : w∈ball 0 r
  · exact hm (ball_subset_closedBall h)
  · exact (hm hsmall).trans (hq w ⟨hw,h⟩).le

theorem minimum_radius {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t)
    (hgen : (p.1 ⬝ᵥ p.2)^2<1) (W : Axes) {r R : ℝ} (hr : 0<r) (hR : 0<R) :
    minimum p b ht W r =ᶠ[𝓝 0] minimum p b ht W R := by
  obtain ⟨u,hu,he⟩:=graph_family hp ht
  let K (z : ℝ×E₄) := u (z.1 • W,z.2)
  have hc : Continuous K := hu.continuous.comp ((continuous_fst.smul continuous_const).prodMk continuous_snd)
  have hs : ∀ v : E₄,v≠0 → K (0,0)<K (0,v) := by
    simpa only [K,zero_smul,he.self_of_nhds,graph,field_zero hp ht] using (growth_and_global hp ht hgen).2
  have hto : Tendsto (fun q : ℝ=>q • W) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.smul (continuous_const (y:=W))).tendsto (0:ℝ)
  have hg : ∀ᶠ q in 𝓝 (0:ℝ),graph p b ht W q=fun v=>K (q,v) := by
    filter_upwards [hto.eventually he] with q hq
    funext v; change graph p b ht W q v=u (q • W,v)
    rw [hq,graph,graph,field_scale]
  have hn : ∀ᶠ q in 𝓝 (0:ℝ),sInf ((fun v=>K (q,v)) '' closedBall 0 r)=sInf ((fun v=>K (q,v)) '' closedBall 0 R) := by
    rcases le_total r R with h | h
    · exact nested_minima K hc hs hr h
    · exact (nested_minima K hc hs hR h).mono fun _ e=>e.symm
  filter_upwards [hg,hn] with q hg hn
  simpa only [minimum,hg] using hn

/-- Formula (5.5) on every generic flat plane, at every positive Cheeger
time. All three universal phase functions use the same fixed unit graph
ball. Its radius may be changed without affecting any of these jets. -/
theorem relative_quadratic {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t)
    (hgen : (p.1 ⬝ᵥ p.2)^2<1) : ∃ δ : ℝ, Real.cos δ=p.1 ⬝ᵥ p.2 ∧ ∀ W : Axes,
      let x:=b ⬝ᵥ W.1
      let y:=b ⬝ᵥ W.2
      secondMinimum p b ht W 1=x^2*phaseQuadratic ht 1 0 1 δ+y^2*phaseQuadratic ht 0 1 1 δ+
        2*x*y*mixedPhase ht 1 δ := by
  obtain ⟨δ,hδ,hphase⟩:=normalized_eq_phase hp ht
  obtain ⟨r,hr,hQ⟩:=projected_quadratic hp ht (background_growth hp ht hgen)
  have he (W : Axes) : secondMinimum p b ht W r=secondMinimum p b ht W 1 := by
    rw [secondMinimum,secondMinimum,(minimum_radius hp ht hgen W hr zero_lt_one).iteratedDeriv_eq 2]
  have hF (A B : ℝ) : normalizedSecond p b ht r A B=phaseQuadratic ht A B 1 δ :=
    (he (A • b,B • b)).trans (hphase _ _ _)
  exact ⟨δ,hδ,fun W=>by simpa only [he,hF,mixedPhase] using hQ W⟩

end Petersen.DiagonalAxes
