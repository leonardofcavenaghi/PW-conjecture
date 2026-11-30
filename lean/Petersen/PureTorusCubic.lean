import Petersen.LongitudeCubicMean

/-! # The averaged cubic of the equatorial fixed-base minima at Cheeger time one -/

noncomputable section
namespace Petersen.HorizontalAxis

open Certificate Certificate.BackgroundJets Coefficients Perturbation MetricFamily
open MeasureTheory Filter Topology Metric Real
open scoped ContDiff

/-- The cubic Taylor coefficient in the physical plane graph at longitudes θ and θ+δ.
The selector is written in the single reference chart before longitude rotation. -/
def phaseCubic (g : AmplitudeSpace → TotalMetric) (φ : ℝ → Parameters → Certificate.Vec)
    (c d δ θ : ℝ) : ℝ :=
  iteratedDeriv 3 (fun q : ℝ =>
    phaseGraph (g (q • cdDirection c d)) θ (cos_sq_add_sin_sq δ)
      (φ δ (q • phaseDirection c d θ))) 0 / 6

/-- At t = 1 the iterated equatorial mean, taken in relative phase and simultaneous
longitude, is exactly c d²/144. A single genuine submersion family and the same
local selections work simultaneously for every c,d. The fixed-base slice is
transverse for sin δ ≠ 0. Its remaining phases form a null set. -/
theorem minimizing_torus_cubic_mean :
    ∃ (g : AmplitudeSpace → TotalMetric) (b : AmplitudeSpace → BaseMetric)
      (φ : ℝ → Parameters → Certificate.Vec),
      (∀ w, ProjectionSubmersion (g w) (b w)) ∧ RealizesRays g ∧
      (∀ δ : ℝ, sin δ ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ δ 0 = 0 ∧ ContDiffAt ℝ ∞ (φ δ) 0 ∧
        ∀ c d θ : ℝ, ∀ᶠ q : ℝ in 𝓝 0,
          φ δ (q • phaseDirection c d θ) ∈ ball 0 r ∧
          IsMinOn (phaseGraph (g (q • cdDirection c d)) θ (cos_sq_add_sin_sq δ))
            (closedBall 0 r) (φ δ (q • phaseDirection c d θ))) ∧
      (∀ c d δ : ℝ, sin δ ≠ 0 → angularMean (phaseCubic g φ c d δ) = c*d^2/144) ∧
      ∀ c d : ℝ, angularMean (fun δ => angularMean (phaseCubic g φ c d δ)) = c*d^2/144 := by
  classical
  obtain ⟨g,b,hp,hray,hmin⟩ := minimizing_longitude_mean
  have hm (δ : ℝ) (hs : sin δ ≠ 0) := hmin (cos δ) (sin δ) (sin δ^2)
    ⟨rfl,Real.cos_sq' δ,sq_pos_of_ne_zero hs⟩
  let φ (δ : ℝ) : Parameters → Certificate.Vec := if hs : sin δ ≠ 0 then (hm δ hs).choose else 0
  have hmean (c d δ : ℝ) (hs : sin δ ≠ 0) :
      angularMean (phaseCubic g φ c d δ) = c*d^2/144 := by
    obtain ⟨_,_,_,_,hh⟩ := (hm δ hs).choose_spec
    change angularMean (fun θ => _) = _
    simpa only [phaseCubic,φ,dif_pos hs] using (hh c d).2
  refine ⟨g,b,φ,hp,hray,?_,hmean,?_⟩
  · intro δ hs
    obtain ⟨r,hr,hzero,hsm,hh⟩ := (hm δ hs).choose_spec
    simp only [φ,dif_pos hs]
    refine ⟨r,hr,hzero,hsm,?_⟩
    intro c d θ
    have ht : Tendsto (fun q : ℝ => q • phaseDirection c d θ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.smul (continuous_const (y:=phaseDirection c d θ))).tendsto (0:ℝ)
    have ht' : Tendsto (hm δ hs).choose (𝓝 0) (𝓝 0) := by
      simpa only [hzero] using hsm.continuousAt.tendsto
    exact ((ht'.comp ht).eventually (ball_mem_nhds _ hr)).and ((hh c d).1 θ)
  · intro c d
    have hae : ∀ᵐ δ : ℝ, sin δ ≠ 0 := by
      filter_upwards [(Set.countable_range (fun n : ℤ => (n:ℝ)*π)).ae_notMem volume] with δ hδ
      exact fun hx => hδ (Real.sin_eq_zero_iff.mp hx)
    have he : ∫ δ in (0:ℝ)..2*π, angularMean (phaseCubic g φ c d δ) =
        ∫ _ in (0:ℝ)..2*π, c*d^2/144 := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae] with δ hs _ using hmean c d δ hs
    rw [angularMean,he,intervalIntegral.integral_const]
    simp [smul_eq_mul,Real.pi_ne_zero]

end Petersen.HorizontalAxis
