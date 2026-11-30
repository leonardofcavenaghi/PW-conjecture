import Petersen.ReflectionAxialGraph
import Petersen.EvenGraphMinimum
import Petersen.CubicPolarization

/-! # The reduced pure c,d family at the two axial test frames -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open MetricFamily GaugeComparison Filter Topology Metric
open scoped ContDiff

def cdDirection (c d : ℝ) : AmplitudeSpace := ![0,0,c,d]

private theorem ray_tends (v : AmplitudeSpace) : Tendsto (fun q : ℝ => q • v) (𝓝 0) (𝓝 0) := by
  simpa using (continuous_id.smul (continuous_const (y:=v))).tendsto (0:ℝ)

abbrev RealizesRays (g : AmplitudeSpace → TotalMetric) := ∀ v : AmplitudeSpace, ∀ᶠ q : ℝ in 𝓝 0,
  ∀ p X Y, (g (q • v)).inner p X Y = assembled (t:=1) zero_lt_one (amplitudes v) uncorrected q p X Y

theorem axial_ray_sign {g : AmplitudeSpace → TotalMetric} (hg : RealizesRays g) (c d : ℝ)
    (ax : Axis) {a b : ℝ} (h : a^2+b^2=1) :
    ∀ᶠ q : ℝ in 𝓝 0, ∀ v, intrinsicAxialGraph (g (q • cdDirection c d)) ax h (-v) =
      intrinsicAxialGraph (g (q • cdDirection c (-d))) ax h v := by
  have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  filter_upwards [pureCD_curvature_reflect (t:=1) zero_lt_one c d hf (fun _ => rfl),hg (cdDirection c d),
    hg (cdDirection c (-d))] with q href hp hn v
  exact axial_graph_sign (href _ _ hp hn) ax h v

theorem reduced_even {g : AmplitudeSpace → TotalMetric} (hg : RealizesRays g) (ax : Axis)
    {a b : ℝ} (h : a^2+b^2=1) {φ : AmplitudeSpace → Vec} {r : ℝ} (hr : 0<r)
    (hφ : φ 0=0) (hsm : ContinuousAt φ 0)
    (hm : ∀ᶠ v in 𝓝 0, IsMinOn (intrinsicAxialGraph (g v) ax h) (closedBall 0 r) (φ v)) (c d : ℝ) :
    let m (v : AmplitudeSpace) := intrinsicAxialGraph (g v) ax h (φ v)
    (fun q : ℝ => m (q • cdDirection c (-d))) =ᶠ[𝓝 0] fun q => m (q • cdDirection c d) := by
  let p := cdDirection c d
  let n := cdDirection c (-d)
  have ht : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [hφ] using hsm.tendsto
  have hto (x : AmplitudeSpace) : ∀ᶠ q : ℝ in 𝓝 0, φ (q • x) ∈ closedBall 0 r :=
    (ht.comp (ray_tends x)) (closedBall_mem_nhds 0 hr)
  have neg_mem {v : Vec} (hv : v ∈ closedBall 0 r) : -v ∈ closedBall 0 r := by simpa using hv
  filter_upwards [axial_ray_sign hg c d ax h,(ray_tends p).eventually hm,(ray_tends n).eventually hm,
    hto p,hto n] with q he hp hn hv hw
  have e₁ := he (φ (q • n))
  have e₂ := he (-φ (q • p))
  simp only [neg_neg] at e₂
  apply le_antisymm
  · exact (hn (neg_mem hv)).trans_eq e₂.symm
  · exact (hp (neg_mem hw)).trans_eq e₁

set_option maxHeartbeats 1800000 in
theorem reduced_pureC {g : AmplitudeSpace → TotalMetric} (hg : RealizesRays g) (hreg : AmplitudeChartRegular g)
    (h₀ : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric (t:=1) zero_lt_one).inner p X Y)
    {a b z : ℝ} (h : GenericAngle a b z) (ax : Axis)
    {φ : AmplitudeSpace → Vec} {r : ℝ} (hr : 0<r) (hφ : φ 0=0) (hsm : ContinuousAt φ 0)
    (c : ℝ) :
    let hcs : a^2+b^2=1 := by linarith only [h.sin_sq,h.cos_sq]
    (∀ᶠ v in 𝓝 0, IsMinOn (intrinsicAxialGraph (g v) ax hcs) (closedBall 0 r) (φ v)) →
    (fun q : ℝ => intrinsicAxialGraph (g (q • cdDirection c 0)) ax hcs (φ (q • cdDirection c 0))) =ᶠ[𝓝 0] fun _ => 0 := by
  dsimp only
  intro hm
  have hcs : a^2+b^2=1 := by linarith only [h.sin_sq,h.cos_sq]
  let v := cdDirection c 0
  let K (q : ℝ) (w : Vec) := intrinsicAxialGraph (g (q • v)) ax hcs w
  let J (w : ℝ × Vec) : AmplitudeSpace × Vec := (w.1 • v,w.2)
  have hJ : ContDiff ℝ ∞ J := (contDiff_fst.smul (contDiff_const (c:=v))).prodMk contDiff_snd
  have hK : ContDiff ℝ ∞ (Function.uncurry K) := by
    change ContDiff ℝ ∞ ((fun x : AmplitudeSpace × Vec => intrinsicAxialGraph (g x.1) ax hcs x.2) ∘ J)
    exact (axial_amplitude_smooth (g:=g) hreg ax hcs).comp hJ
  have hzero : K 0 0=0 := by
    dsimp only [K]; rw [zero_smul,axial_metric_background h₀ h ax]
    change 4 * rayCurvature ax a b 0 ![1,0,0,0] ![0,0,1,0] = 0
    rw [graph_background_zero h,mul_zero]
  have hbound (w : Vec) : 4*graphLower a b w ≤ K 0 w := by
    dsimp only [K]; rw [zero_smul,axial_metric_background h₀ h ax]
    exact mul_le_mul_of_nonneg_left (graph_background_lower h ax w) (by norm_num)
  have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  have hcentral : ∀ᶠ q in 𝓝 (0:ℝ), K q 0=0 := by
    filter_upwards [hg v,eventually_vert_positive (t:=1) zero_lt_one (pureC c) hf] with q hq hp
    let k := smoothTotal (t:=1) zero_lt_one (pureC c) uncorrected q hf hp
    have hchart (p : Total) : chartMetric (g (q • v)) p = chartMetric k p :=
      funext fun _ => funext fun _ => funext fun _ => (hq _ _ _).trans (smoothTotal_assembled _ _ _ _ _ hp _ _ _).symm
    have he : K q 0 = intrinsicAxialGraph k ax hcs 0 := by
      cases ax <;> simp only [K,intrinsicAxialGraph,curvatureNumerator,hchart]
    exact he.trans (axial_pureC_zero _ _ _ hf (fun _ => rfl) hp ax hcs)
  obtain ⟨⟨R,hR,hn⟩,_⟩ := even_graph_flat_minimum (K:=K)
    ⟨Function.uncurry K,hK,.of_forall fun _ _ => rfl⟩
    (.of_forall fun w hw => hzero.symm ▸ (mul_pos (by norm_num) (graphLower_pos h hw)).trans_le (hbound w))
    (fun u hu he => normalHessian_invertible_of_growth hu 0 fun w hw => by
      refine ⟨4*graphLower a b w,mul_pos (by norm_num) (graphLower_pos h hw),.of_forall fun q => ?_⟩
      rw [he,he,hzero,sub_zero]
      calc 4*graphLower a b w*q^2 = 4*graphLower a b (q • w) := by rw [graphLower_smul]; ring
           _ ≤ _ := hbound _)
    (by simpa only [neg_zero] using axial_ray_sign hg c 0 ax hcs) hcentral
  have hto : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [hφ] using hsm.tendsto
  have he := min_germ (u:=K) (k:=K) (ψ:=fun _ => 0) hr hR (hto.comp (ray_tends v))
    tendsto_const_nhds ((ray_tends v).eventually hm) hn (.of_forall fun _ _ => rfl)
  exact he.trans hcentral

end Petersen.Certificate.BackgroundJets
