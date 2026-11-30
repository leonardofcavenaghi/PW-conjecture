import Petersen.CubicCircleMean
import Petersen.HorizontalAxisTests

/-! # The longitude average of the minimizing cubic on every generic equatorial torus orbit -/

noncomputable section
namespace Petersen.HorizontalAxis
open Certificate Certificate.BackgroundJets Perturbation MetricFamily BackgroundCurvature Real Coefficients Filter Topology Metric
open scoped ContDiff

def phaseDirection (c d θ : ℝ) : Parameters := (c,d • (cos θ • ex + (-sin θ) • ey))

private theorem phase_decomposition (c d θ : ℝ) : phaseDirection c d θ =
    (c,0) + cos θ • (0,d • ex) + sin θ • (0,(-d) • ey) := by
  apply Prod.ext
  · change c = c + cos θ * 0 + sin θ * 0; ring
  · change _ = (0:Background.Vec) + cos θ • (d • ex) + sin θ • ((-d) • ey)
    simp [phaseDirection,mul_comm]

private theorem axis_ray_tends {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (v : A) :
    Tendsto (fun q : ℝ => q • v) (𝓝 0) (𝓝 0) := by
  simpa using (continuous_id.smul (continuous_const (y:=v))).tendsto (0:ℝ)

/-- A cubic on all amplitudes has the required mean when its four cardinal
samples have the required values. -/
theorem phase_mean_of_axial (T : Parameters [×3]→L[ℝ] ℝ) (c d : ℝ)
    (hs : ∀ (u : ℝ) (ax : Axis), let w : Background.Vec := match ax with | .x => ex | .y => ey
      T (fun _ => (c,u • w))/6 = c*u^2/144) :
    angularMean (fun θ => T (fun _ => phaseDirection c d θ)/6) = c*d^2/144 := by
  let L := (1/6:ℝ) • T
  have hL (v : Parameters) : L (fun _ => v)=T (fun _ => v)/6 := by simp [L,div_eq_mul_inv,mul_comm]
  have H := CubicSelection.cubic_circle_mean L (c,0) (0,d • ex) (0,(-d) • ey)
  dsimp only at H
  simp_rw [← phase_decomposition,hL] at H
  rw [H]
  have hx := hs d .x
  have hx' := hs (-d) .x
  have hy := hs d .y
  have hy' := hs (-d) .y
  dsimp only at hx hx' hy hy'
  have east : phaseDirection c d 0 = (c,d • ex) := by simp [phaseDirection]
  have west : phaseDirection c d π = (c,(-d) • ex) := by simp [phaseDirection]
  have north : phaseDirection c d (-(π/2)) = (c,d • ey) := by simp [phaseDirection]
  have south : phaseDirection c d (π/2) = (c,(-d) • ey) := by simp [phaseDirection]
  rw [east,west,north,south,hx,hx',hy,hy']
  ring

/-- At every generic relative phase, the circle average is taken on true
minima of the physical sphere-product family with the fixed east d-axis.
All longitudes and all real c,d use the same four-parameter family. -/
theorem minimizing_longitude_mean :
    ∃ (g : AmplitudeSpace → TotalMetric) (b : AmplitudeSpace → BaseMetric),
      (∀ w, ProjectionSubmersion (g w) (b w)) ∧ RealizesRays g ∧
      ∀ a b z (h : GenericAngle a b z), let hc : a^2+b^2=1 := by linarith only [h.sin_sq,h.cos_sq]
        ∃ (φ : Parameters → Certificate.Vec) (r : ℝ), 0<r ∧ φ 0=0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
          ∀ c d : ℝ, let K (θ q : ℝ) := phaseGraph (g (q • cdDirection c d)) θ hc
            let γ (θ q : ℝ) := φ (q • phaseDirection c d θ)
            (∀ θ, ∀ᶠ q in 𝓝 0, IsMinOn (K θ q) (closedBall 0 r) (γ θ q)) ∧
            angularMean (fun θ => iteratedDeriv 3 (fun q => K θ q (γ θ q)) 0 / 6) = c*d^2/144 := by
  obtain ⟨g,b,hproj,hrays,hax⟩ := pure_axial_cubic
  refine ⟨g,b,hproj,hrays,?_⟩
  intro a b z h
  dsimp only
  have hc : a^2+b^2=1 := by linarith only [h.sin_sq,h.cos_sq]
  let G := graph (t:=1) zero_lt_one (param hc)
  obtain ⟨φ,r,hr,hφ,hs,hm,hjets⟩ := axis_vector_minimum h
  have hto : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [hφ] using hs.continuousAt.tendsto
  let T := iteratedFDeriv ℝ 3 (fun w => G w (φ w)) 0
  have jets (v : Parameters) : iteratedDeriv 3 (fun q : ℝ => G (q • v) (φ (q • v))) 0 = T (fun _ => v) := hjets 3 v
  refine ⟨φ,r,hr,hφ,hs,?_⟩
  intro c d
  have eval (θ : ℝ) : (fun q : ℝ => phaseGraph (g (q • cdDirection c d)) θ hc (φ (q • phaseDirection c d θ))) =ᶠ[𝓝 0]
      fun q : ℝ => G (q • phaseDirection c d θ) (φ (q • phaseDirection c d θ)) :=
    (phase_ray hrays θ c d hc).mono fun q hq => hq _
  constructor
  · intro θ
    filter_upwards [(axis_ray_tends (phaseDirection c d θ)).eventually hm,phase_ray hrays θ c d hc] with q hq he
    exact (funext he).symm ▸ hq
  · have eqn (θ : ℝ) : iteratedDeriv 3 (fun q : ℝ => phaseGraph (g (q • cdDirection c d)) θ hc
        (φ (q • phaseDirection c d θ))) 0 /6 = T (fun _ => phaseDirection c d θ)/6 :=
      congrArg (·/6) (((eval θ).iteratedDeriv_eq 3).trans (jets _))
    simp_rw [eqn]
    apply phase_mean_of_axial
    intro u ax
    let w : Background.Vec := match ax with | .x => ex | .y => ey
    let v : Parameters := (c,u • w)
    obtain ⟨ψ,R,hR,hψ,hsm,hn,hcoeff⟩ := hax a b z h ax
    have hψt : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hψ] using hsm.continuousAt.tendsto
    have he := min_germ hR hr (hψt.comp (axis_ray_tends (cdDirection c u))) (hto.comp (axis_ray_tends v))
      ((axis_ray_tends (cdDirection c u)).eventually hn) ((axis_ray_tends v).eventually hm)
      (axial_test_ray hrays c u ax hc)
    exact (congrArg (·/6) ((jets v).symm.trans (he.iteratedDeriv_eq 3).symm)).trans (hcoeff c u).2

end Petersen.HorizontalAxis
