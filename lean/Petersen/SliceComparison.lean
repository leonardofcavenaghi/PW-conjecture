import Petersen.NormalMinimum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

/-! # Comparing normal graphs in the curvature reduction of Section 4 -/

noncomputable section
open Filter Metric Set Topology
open scoped ContDiff
namespace Petersen

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Taylor's first-order estimate on a ball, with the operator norm of the
second derivative bounded on the entire segment between the two points. -/
theorem linearization_error {f : V → W} {x y : V} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ z ∈ closedBall x (dist y x), DifferentiableAt ℝ f z)
    (hd : ∀ z ∈ closedBall x (dist y x), DifferentiableAt ℝ (fderiv ℝ f) z)
    (h₂ : ∀ z ∈ closedBall x (dist y x), ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ K) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ K * ‖y-x‖^2 := by
  let B := closedBall x (dist y x)
  have hB : Convex ℝ B := convex_closedBall _ _
  have hx : x ∈ B := mem_closedBall_self dist_nonneg
  have hlin (z : V) (hz : z ∈ B) : ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * ‖y-x‖ := by
    refine (hB.norm_image_sub_le_of_norm_fderiv_le hd h₂ hx hz).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa only [B,mem_closedBall,dist_eq_norm] using hz) hK
  have hy : y ∈ B := mem_closedBall.mpr le_rfl
  simpa only [pow_two, mul_assoc] using hB.norm_image_sub_le_of_norm_fderiv_le' hf hlin hx hy

omit [NormedSpace ℝ V] in
private theorem nearby_ball_bound {P : Type*} [TopologicalSpace P]
    {φ ψ : ℝ → V} {p : V} (hφ : Tendsto φ (𝓝 0) (𝓝 p))
    (hψ : Tendsto ψ (𝓝 0) (𝓝 p)) {H : ℝ × V → P} {U : Set P}
    (hH : ContinuousAt H (0,p)) (hU : U ∈ 𝓝 (H (0,p))) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w ∈ closedBall (φ s) (dist (ψ s) (φ s)), H (s,w) ∈ U := by
  obtain ⟨A,hA,D,hD,hAD⟩ := mem_nhds_prod_iff.mp (hH hU)
  obtain ⟨r,hr,hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hD
  have hlim : Tendsto (fun s => dist (ψ s) (φ s) + dist (φ s) p) (𝓝 0) (𝓝 0) := by
    simpa using (hψ.dist hφ).add (hφ.dist (tendsto_const_nhds (x := p)))
  filter_upwards [hA,hlim (gt_mem_nhds hr)] with s hs hsball
  intro w hw
  exact hAD (mk_mem_prod hs (hrD (closedBall_subset_closedBall' (le_of_lt hsball) hw)))

/-- A twice-smooth curve and its tangent line differ by at most a constant
times the square of the deformation parameter. -/
theorem curve_linearization {φ : ℝ → V} (hφ : ContDiff ℝ 2 φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ‖φ s - φ 0 - s • deriv φ 0‖ ≤ L*s^2 := by
  let H := fderiv ℝ (fderiv ℝ φ)
  have hc : Continuous H := (hφ.fderiv_right (m := 1) (by decide)).continuous_fderiv (by decide)
  let L := ‖H 0‖ + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hbound : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w ∈ closedBall (0:ℝ) (dist s 0), ‖H w‖ < L := by
    apply nearby_ball_bound (φ := fun _ => (0:ℝ)) (ψ := id) (p := 0) tendsto_const_nhds tendsto_id
      (H := fun p : ℝ × ℝ => ‖H p.2‖) (U := Iio L)
    · exact (continuous_norm (E := ℝ →L[ℝ] ℝ →L[ℝ] V)).continuousAt.comp ((hc.comp continuous_snd).continuousAt)
    · exact gt_mem_nhds (by dsimp [L]; linarith)
  refine ⟨L,hL,?_⟩
  filter_upwards [hbound] with s hs
  have h := linearization_error (x := 0) (y := s) hL (fun x _ => hφ.differentiable (by decide) x)
    (fun x _ => (hφ.fderiv_right (m := 1) (by decide)).differentiable (by decide) x)
    (fun x hx => (hs x hx).le)
  simpa only [sub_zero,Real.norm_eq_abs,sq_abs,fderiv_eq_smul_deriv] using h

/-- Along a stationary normal graph, any second-order error in normal position
affects the reduced curvature only at order four. This also applies where the
graph is over an exceptional plane. -/
theorem stationary_graph_comparison {u : ℝ → V → ℝ} {φ ψ : ℝ → V} {p : V}
    (hu : ∀ s, ContDiff ℝ 2 (u s))
    (hH : ContinuousAt (fun q : ℝ × V => fderiv ℝ (fderiv ℝ (u q.1)) q.2) (0,p))
    (hφ : Tendsto φ (𝓝 0) (𝓝 p)) (hψ : Tendsto ψ (𝓝 0) (𝓝 p))
    (hstat : ∀ᶠ s in 𝓝 0, fderiv ℝ (u s) (φ s) = 0)
    {L : ℝ} (hpos : ∀ᶠ s in 𝓝 0, ‖ψ s - φ s‖ ≤ L*s^2) :
    ∃ K : ℝ, ∀ᶠ s in 𝓝 0, |u s (ψ s) - u s (φ s)| ≤ K*s^4 := by
  let H := fun q : ℝ × V => fderiv ℝ (fderiv ℝ (u q.1)) q.2
  let M := ‖H (0,p)‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound := nearby_ball_bound (H := fun q => ‖H q‖) hφ hψ ((continuous_norm (E := V →L[ℝ] V →L[ℝ] ℝ)).continuousAt.comp hH) (U := Iio M) (gt_mem_nhds (by dsimp [M]; linarith))
  refine ⟨M*L^2, ?_⟩
  filter_upwards [hbound,hstat,hpos] with s hb hs hd
  have hh := linearization_error (x := φ s) (y := ψ s) hM
    (fun x _ => (hu s).differentiable (by decide) x)
    (fun x _ => ((hu s).fderiv_right (m := 1) (by decide)).differentiable (by decide) x)
    (fun x hx => le_of_lt (hb x hx))
  simp only [hs, ContinuousLinearMap.zero_apply, sub_zero,Real.norm_eq_abs] at hh
  calc |u s (ψ s) - u s (φ s)| ≤ M * ‖ψ s - φ s‖^2 := hh
       _ ≤ M*(L*s^2)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hM
       _ = _ := by ring

end Petersen
