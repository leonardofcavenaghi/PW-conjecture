import Petersen.GaugeComparisonRegularity

/-! # Reduced quadratic comparisons for smooth coordinate metric families -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen.GaugeComparison
open FlatCoordinates LocalComparison
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem comparison_germ {u v : ℝ × V → ℝ}
    (h : ∀ᶠ s in 𝓝 0, ∀ z, u (s,z) = v (s,z)) :
    (∀ z, timeVariation u z = timeVariation v z) ∧
    (∀ᶠ s in 𝓝 0, ∀ z, normalDifferential u (s,z) = normalDifferential v (s,z)) := by
  constructor
  · intro z
    have he : (fun s => u (s,z)) =ᶠ[𝓝 0] (fun s => v (s,z)) := h.mono fun s hs => hs z
    exact he.deriv_eq
  · filter_upwards [h.eventually_nhds] with s hs
    intro z
    have he : u =ᶠ[𝓝 (s,z)] v :=
      ((continuous_fst.continuousAt : ContinuousAt (Prod.fst : ℝ × V → ℝ) (s,z)).tendsto.eventually hs).mono
        fun q hq => hq q.2
    simp [normalDifferential,he.fderiv_eq]

/-- Both stationary graph velocities match. The normalized second reduced
curvature difference is the linear curvature of the second metric coefficient
difference, evaluated on the unperturbed plane. All nondegeneracy hypotheses
are at the reference parameter and the curves need only be locally C¹. -/
theorem reduced_quadratic {G H : Family} (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H)
    {T : Submodule ℝ E₄} {Ω : Set E₄} (hΩ : IsOpen Ω)
    (hj : VanishingJets T Ω (slice (firstDifference G H) 0))
    (hbg : slice G 0 = slice H 0) {x X Y : E₄} (hx : x ∈ Ω) (ht : x ∈ T) (hX : X ∈ T) (hY : Y ∈ T)
    (hn : (metricMatrix (slice G 0) x).det ≠ 0)
    (hpar : ∀ a ∈ T, ∀ b ∈ T, ∀ c, christoffel (slice G 0) x a b c = 0)
    (A B : V →L[ℝ] E₄) {φ ψ : ℝ → V} (hφ : ContDiffAt ℝ 1 φ 0) (hψ : ContDiffAt ℝ 1 ψ 0)
    (hφ₀ : φ 0 = 0) (hψ₀ : ψ 0 = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ (fun z => graphCurvature G x X Y A B (0,z))) 0))
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential (graphCurvature G x X Y A B) (s,φ s) = 0)
    (hs' : ∀ᶠ s in 𝓝 0, normalDifferential (graphCurvature H x X Y A B) (s,ψ s) = 0) :
    deriv φ 0 = deriv ψ 0 ∧
    (iteratedDeriv 2 (fun s => graphCurvature G x X Y A B (s,φ s)) 0 -
      iteratedDeriv 2 (fun s => graphCurvature H x X Y A B (s,ψ s)) 0)/2 =
      principalCurvature (slice (secondDifference G H) 0) x X Y / 2 := by
  let g := graphCurvature G x X Y A B
  let h := graphCurvature H x X Y A B
  obtain ⟨u,hu,hug⟩ := graph_smooth_germ hg x X Y A B hn
  obtain ⟨v,hv,hvh⟩ := graph_smooth_germ hh x X Y A B (hbg ▸ hn)
  have htime {f : ℝ × V → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ (timeVariation f) := by
    have he (z : V) : timeVariation f z = fderiv ℝ f (0,z) (1,0) := by
      have ht : HasDerivAt (fun s : ℝ => (s,z)) (1,0) 0 := (hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)
      exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 ht).deriv
    rw [funext he]
    exact (((hf.fderiv_right (m := ∞) (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const).differentiable (by simp)
  obtain ⟨htu,hsu⟩ := comparison_germ hug
  obtain ⟨htv,hsv⟩ := comparison_germ hvh
  have hmatch := graph_mixed hg hh hΩ hj hbg hx ht hX hY hn hpar A B
  rw [←funext htu,←funext htv] at hmatch
  have hforce : fderiv ℝ (timeVariation u) 0 = fderiv ℝ (timeVariation v) 0 :=
    sub_eq_zero.mp <| (fderiv_fun_sub (htime hu 0) (htime hv 0)).symm.trans hmatch.fderiv
  have h₀ (z : V) : u (0,z) = v (0,z) := by
    rw [hug.self_of_nhds z,hvh.self_of_nhds z,graphCurvature,graphCurvature,hbg]
  have hu₀ : (fun z => u (0,z)) = fun z => g (0,z) := funext hug.self_of_nhds
  have hs₁ := hsu.and hs |>.mono fun s ⟨h₁,h₂⟩ => (h₁ (φ s)).trans h₂
  have hs₂ := hsv.and hs' |>.mono fun s ⟨h₁,h₂⟩ => (h₁ (ψ s)).trans h₂
  obtain ⟨hvel, hcoef⟩ := compare_stationary hu hv hφ hψ hφ₀ hψ₀ h₀ hforce (hu₀ ▸ hinj) hs₁ hs₂
  have hco {u g : ℝ × V → ℝ} (hu : ∀ᶠ s in 𝓝 0, ∀ z, u (s,z) = g (s,z)) (f : ℝ → V) :
      iteratedDeriv 2 (fun s => u (s,f s)) 0 = iteratedDeriv 2 (fun s => g (s,f s)) 0 := by
    have he : (fun s => u (s,f s)) =ᶠ[𝓝 0] fun s => g (s,f s) := hu.mono fun s h => h (f s)
    exact he.iteratedDeriv_eq 2
  rw [hco hug φ,hco hvh ψ,hco hug (fun _ => 0),hco hvh (fun _ => 0)] at hcoef
  simp only [graphCurvature,affine_zero] at hcoef
  exact ⟨hvel, hcoef.trans (fixed_quadratic hg hh hΩ hj hbg hx ht hX hY hn hpar)⟩

end Petersen.GaugeComparison
