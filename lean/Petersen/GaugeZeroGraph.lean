import Petersen.CoordinateChange
import Petersen.GaugeComparisonAngular

/-! # A stationary zero plane of a local pullback in affine graph coordinates -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen.GaugeComparison
open FlatCoordinates ChartCurvature
variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]

private theorem near_invertible {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    {D : ℝ → N →L[ℝ] N} (h : ContinuousAt D 0) (h₀ : D 0 = ContinuousLinearMap.id ℝ N) :
    ∀ᶠ s in 𝓝 0, (D s).IsInvertible := by
  have hunit : IsUnit (D 0) := h₀ ▸ isUnit_one
  filter_upwards [h.tendsto.eventually (Units.isOpen.mem_nhds hunit)] with s hs
  obtain ⟨u,hu⟩ := hs
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := (↑(u⁻¹) : N →L[ℝ] N))
  · change D s * ↑(u⁻¹) = 1
    rw [←hu,Units.mul_inv]
  · change ↑(u⁻¹) * D s = 1
    rw [←hu,Units.inv_mul]

/-- The graph correction in a fixed complementary space N. It is the exact
solution of the requirement that the mapped vector have zero normal component. -/
def normalCorrection (J : ℝ → E₄ →L[ℝ] E₄) (Q : E₄ →L[ℝ] N) (I : N →L[ℝ] E₄) (X : E₄) (s : ℝ) :=
  -((Q.comp ((J s).comp I)).inverse (Q (J s X)))

theorem normalCorrection_spec {J : ℝ → E₄ →L[ℝ] E₄} (hJ : ContDiffAt ℝ 1 J 0)
    (h₀ : J 0 = ContinuousLinearMap.id ℝ E₄) (Q : E₄ →L[ℝ] N) (I : N →L[ℝ] E₄)
    (hQI : Q.comp I = ContinuousLinearMap.id ℝ N) {X : E₄} (hX : Q X = 0) :
    normalCorrection J Q I X 0 = 0 ∧ ContDiffAt ℝ 1 (normalCorrection J Q I X) 0 ∧
      ∀ᶠ s in 𝓝 0, Q (J s (X+I (normalCorrection J Q I X s))) = 0 := by
  let D (s : ℝ) := Q.comp ((J s).comp I)
  have hD : ContDiffAt ℝ 1 D 0 := contDiffAt_const.clm_comp (hJ.clm_comp contDiffAt_const)
  have hz : D 0 = ContinuousLinearMap.id ℝ N := by simp [D,h₀,hQI]
  refine ⟨by simp [normalCorrection,h₀,hX], ?_, ?_⟩
  · have hi := (contDiffAt_map_inverse (n := 1) (ContinuousLinearEquiv.refl ℝ N))
    rw [show (ContinuousLinearEquiv.refl ℝ N).toContinuousLinearMap = D 0 from hz.symm] at hi
    exact ((hi.comp 0 hD).clm_apply (Q.contDiff.contDiffAt.comp 0 (hJ.clm_apply contDiffAt_const))).neg
  · filter_upwards [near_invertible hD.continuousAt hz] with s hs
    change Q (J s (X + I (-(D s).inverse (Q (J s X))))) = 0
    simp only [map_add,map_neg]
    rw [show Q (J s (I ((D s).inverse (Q (J s X))))) = _ from
      hs.self_apply_inverse (Q (J s X))]
    exact add_neg_cancel _

private theorem dir_congr {f g : E₄ → ℝ} {x : E₄} (he : f =ᶠ[𝓝 x] g) (a : E₄) :
    direction a f =ᶠ[𝓝 x] direction a g :=
  (he.fderiv (𝕜 := ℝ)).mono fun _ h => congrArg (fun L : E₄ →L[ℝ] ℝ => L a) h

theorem curvature_germ {g h : ChartTensor} {x : E₄} (he : ∀ a b, (fun y => g y a b) =ᶠ[𝓝 x] fun y => h y a b)
    (X Y : E₄) : coordinateCurvature g x X Y = coordinateCurvature h x X Y := by
  have hM : metricMatrix g x = metricMatrix h x := Matrix.ext fun i j => (he _ _).eq_of_nhds
  have h₁ (a b c : E₄) := (dir_congr (he a b) c).eq_of_nhds
  have h₂ (a b c d : E₄) := (dir_congr (dir_congr (he a b) c) d).eq_of_nhds
  simp only [coordinateCurvature,hM,christoffel,principalCurvature,h₁,h₂]

abbrev graphFirst (I : N →L[ℝ] E₄) := I.comp (ContinuousLinearMap.fst ℝ N N)
abbrev graphSecond (I : N →L[ℝ] E₄) := I.comp (ContinuousLinearMap.snd ℝ N N)

/-- Pulling back a fixed zero plane gives a genuine C¹ stationary zero graph.
The local reparametrizations fix x and are tangent to the identity at time zero.
The background is nonnegative at x and vanishes on the kernel of Q. -/
theorem stationary_pullback_zero {H : Family} (hH : ContDiff ℝ ∞ H)
    {G : MetricField} (hG : ContDiff ℝ ∞ G) (hsy : ∀ y a b, G y a b = G y b a)
    (x X Y : E₄) (hn : IsUnit (metricMatrix (tensor G) x).det)
    (Q : E₄ →L[ℝ] N) (I : N →L[ℝ] E₄) (hQI : Q.comp I = ContinuousLinearMap.id ℝ N)
    (hX : Q X = 0) (hY : Q Y = 0)
    (hpos : ∀ a b, 0 ≤ coordinateCurvature (tensor G) x a b)
    (hzero : ∀ a b, Q a = 0 → Q b = 0 → coordinateCurvature (tensor G) x a b = 0)
    (F : ℝ → E₄ → E₄) (hf : ∀ᶠ s in 𝓝 0, ContDiff ℝ ∞ (F s) ∧ F s x = x ∧
      ∀ a b, (fun y => slice H s y a b) =ᶠ[𝓝 x] (fun y => ChartCurvature.pull (F s) G y a b))
    (hJ : ContDiffAt ℝ 1 (fun s => fderiv ℝ (F s) x) 0)
    (hJ₀ : fderiv ℝ (F 0) x = ContinuousLinearMap.id ℝ E₄) :
    let v := graphCurvature H x X Y (graphFirst I) (graphSecond I)
    ∃ ψ : ℝ → N × N, ψ 0 = 0 ∧ ContDiffAt ℝ 1 ψ 0 ∧ ∀ᶠ s in 𝓝 0,
      normalDifferential v (s,ψ s) = 0 ∧ v (s,ψ s) = 0 ∧ ∀ z, 0 ≤ v (s,z) := by
  let J := fun s => fderiv ℝ (F s) x
  let f := normalCorrection J Q I X
  let g := normalCorrection J Q I Y
  let ψ := fun s => (f s,g s)
  let v := graphCurvature H x X Y (graphFirst I) (graphSecond I)
  obtain ⟨hfx,hfs,hfe⟩ := normalCorrection_spec hJ hJ₀ Q I hQI hX
  obtain ⟨hgx,hgs,hge⟩ := normalCorrection_spec hJ hJ₀ Q I hQI hY
  have hx : metricMatrix (slice H 0) x = metricMatrix (tensor G) x := by
    obtain ⟨_,he,hp⟩ := hf.self_of_nhds
    ext i j
    change slice H 0 x _ _ = _
    rw [(hp _ _).eq_of_nhds]
    simp [ChartCurvature.pull,he,hJ₀,metricMatrix,tensor]
  obtain ⟨u,hu,huv⟩ := graph_smooth_germ hH x X Y (graphFirst I) (graphSecond I) (hx ▸ hn.ne_zero)
  refine ⟨ψ,Prod.ext hfx hgx,hfs.prodMk hgs,?_⟩
  filter_upwards [near_invertible hJ.continuousAt hJ₀, hf,hfe,hge,huv.eventually_nhds] with s hs hF hfe hge hm
  obtain ⟨L,hL⟩ := hs
  obtain ⟨hFs,hFx,hfg⟩ := hF
  have hc (z : N × N) : v (s,z) = coordinateCurvature (tensor G) x (J s (X+I z.1)) (J s (Y+I z.2)) := by
    unfold v graphCurvature
    rw [curvature_germ hfg]
    have h:=curvature_change hFs hG hsy x L hL.symm (by rwa [hFx]) (X+I z.1) (Y+I z.2)
    rw [hFx] at h
    dsimp only [J]
    rw [←hL]
    exact h
  have hz : v (s,ψ s) = 0 := (hc _).trans (hzero _ _ hfe hge)
  have hn₀ (z) : 0 ≤ v (s,z) := hc z ▸ hpos _ _
  have hmin : IsLocalMin (fun z => u (s,z)) (ψ s) := by
    exact Filter.Eventually.of_forall fun z => by simpa only [hm.self_of_nhds,←hz] using hn₀ z
  have he : u =ᶠ[𝓝 (s,ψ s)] v :=
    ((continuous_fst.continuousAt : ContinuousAt (Prod.fst : ℝ × (N × N) → ℝ) _).tendsto.eventually hm).mono
      fun w hw => hw w.2
  have hs₀ : normalDifferential u (s,ψ s) = 0 :=
    (normalDifferential_eq hu _ _).trans hmin.fderiv_eq_zero
  exact ⟨by simpa only [normalDifferential,he.fderiv_eq] using hs₀,hz,hn₀⟩

end Petersen.GaugeComparison
