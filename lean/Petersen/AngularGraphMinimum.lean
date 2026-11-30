import Petersen.DiagonalAxisRelative
import Petersen.GaugeComparisonAngular
import Petersen.AngularGaugeReduction

/-! # Comparing actual fixed-base angular graph minima on a common ball -/

noncomputable section
open Filter Topology Metric Set Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation FlatCoordinates Background Antipodal LocalComparison
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

def longitudeLift₁ : E₄ →L[ℝ] E₄ := (ContinuousLinearMap.inr ℝ E₂ E₂).comp (ContinuousLinearMap.fst ℝ E₂ E₂)
def longitudeLift₂ : E₄ →L[ℝ] E₄ := (ContinuousLinearMap.inr ℝ E₂ E₂).comp (ContinuousLinearMap.snd ℝ E₂ E₂)

def longitudeGraph (G : Family) := graphCurvature G 0 (angleInclude X) (angleInclude Y) longitudeLift₁ longitudeLift₂

def longitudeMinimum (G : Family) (r s : ℝ) := sInf ((fun n => longitudeGraph G (s,n)) '' closedBall 0 r)

theorem longitudeGraph_apply (G : Family) (s : ℝ) (n : E₄) :
    longitudeGraph G (s,n)=coordinateCurvature (slice G s) 0 (longitudeX,n.1) (longitudeY,n.2) := by
  let U : E₄ := angleInclude X
  let W : E₄ := angleInclude Y
  have hu : affine U longitudeLift₁ n = (longitudeX,n.1) := by apply Prod.ext <;> simp [U,affine,longitudeLift₁,angleInclude,angleVector,X,longitudeX]
  have hw : affine W longitudeLift₂ n = (longitudeY,n.2) := by apply Prod.ext <;> simp [W,affine,longitudeLift₂,angleInclude,angleVector,Y,longitudeY]
  exact congrArg₂ (coordinateCurvature (slice G s) 0) hu hw

/-- On a generic flag the true fixed-base graph minimum is represented by a
stationary smooth branch, on any prescribed positive radius. -/
theorem longitude_stationary {P : T} {b : V₃} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (hgen : (P.1 ⬝ᵥ P.2)^2 < 1)
    {G : Family} (hG : ContDiff ℝ ∞ G) (h₀ : slice G 0 = tensor (metricField P b t)) {r : ℝ} (hr : 0<r) :
    Function.Injective (fderiv ℝ (fderiv ℝ (fun z => longitudeGraph G (0,z))) 0) ∧
    ∃ φ : ℝ → E₄, ContDiffAt ℝ ∞ φ 0 ∧ φ 0=0 ∧
      (∀ᶠ s in 𝓝 0, normalDifferential (longitudeGraph G) (s,φ s)=0) ∧
      longitudeMinimum G r =ᶠ[𝓝 0] fun s => longitudeGraph G (s,φ s) := by
  obtain ⟨u,hu,he⟩ := graph_smooth_germ hG 0 (angleInclude X) (angleInclude Y) longitudeLift₁ longitudeLift₂ (h₀ ▸ (angular_regular hp ht).ne_zero)
  change ∀ᶠ s in 𝓝 0,∀ n,u (s,n) = longitudeGraph G (s,n) at he
  have hz (n : E₄) : u (0,n) = normalGraph (metricField P b t) 0 longitudeX longitudeY n := by rw [he.self_of_nhds,longitudeGraph_apply,h₀]; rfl
  obtain ⟨growth,global⟩ := DiagonalAxes.growth_and_global hp ht hgen
  have hstrict : ∀ n : E₄, n≠0 → u (0,0) < u (0,n) := fun n hn => by simpa only [hz] using global n hn
  have hH := normalHessian_invertible_of_growth hu 0 (fun n hn => by simpa only [hz] using growth.quadratic n hn)
  obtain ⟨φ,R,hR,hφ,hsm,hmin⟩ := smooth_normal_minimum hu 0 (.of_forall hstrict) hH
  have hU : (fun n => u (0,n)) = fun n => longitudeGraph G (0,n) := funext he.self_of_nhds
  have hinj : Function.Injective (fderiv ℝ (fderiv ℝ (fun n => longitudeGraph G (0,n))) 0) := by
    rw [←hU,←normalHessian_eq_slice hu]; obtain ⟨L,hL⟩ := hH; rw [←hL]; exact L.injective
  refine ⟨hinj,φ,hsm,hφ,?_,?_⟩
  · filter_upwards [hmin,(comparison_germ he).2] with s hs hd
    rw [←hd,normalDifferential_eq hu]
    exact (hs.2.isLocalMin (closedBall_mem_nhds_of_mem hs.1)).fderiv_eq_zero
  · have hR' : ∀ᶠ s in 𝓝 (0:ℝ), sInf ((fun n => u (s,n)) '' closedBall 0 r)=sInf ((fun n => u (s,n)) '' closedBall 0 R) := by
      rcases le_total r R with h | h
      · exact DiagonalAxes.nested_minima u hu.continuous hstrict hr h
      · exact (DiagonalAxes.nested_minima u hu.continuous hstrict hR h).mono fun _ e => e.symm
    filter_upwards [he,hR',hmin] with s hs hr' hm
    change sInf ((fun n => longitudeGraph G (s,n)) '' closedBall 0 r)=_
    rw [←funext hs,hr',←hs (φ s)]
    exact IsLeast.csInf_eq ⟨⟨_,ball_subset_closedBall hm.1,rfl⟩,fun _ ⟨n,hn,he'⟩ => he' ▸ hm.2 hn⟩

/-- A common first metric jet gives an exact difference of genuine reduced
quadratic coefficients. The sole remaining term is the angular operator on
the difference of the second metric coefficients. -/
theorem longitude_minimum_compare {P : T} {b : V₃} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (hgen : (P.1 ⬝ᵥ P.2)^2 < 1)
    {G H : Family} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hG₀ : slice G 0 = tensor (metricField P b t)) (hH₀ : slice H 0 = tensor (metricField P b t))
    (he : slice (timeD G) 0 = slice (timeD H) 0) {r : ℝ} (hr : 0<r) :
    let Δ := fun U W => angularCoefficient G 0 angleInclude U W - angularCoefficient H 0 angleInclude U W
    iteratedDeriv 2 (longitudeMinimum G r) 0/2 - iteratedDeriv 2 (longitudeMinimum H r) 0/2 = operator (Δ X X) (Δ Y Y) (Δ X Y) 0 := by
  obtain ⟨hi,φ,hφ,hφ₀,hs,hmg⟩ := longitude_stationary hp ht hgen hG hG₀ hr
  obtain ⟨_,ψ,hψ,hψ₀,hs',hmh⟩ := longitude_stationary hp ht hgen hH hH₀ hr
  have hz : slice (firstDifference G H) 0 = 0 := by funext x u v; exact sub_eq_zero.mpr (congrArg (fun J : ChartTensor => J x u v) he)
  have hj : VanishingJets (fixed reflectCoords) univ (slice (firstDifference G H) 0) := by rw [hz]; constructor <;> intros <;> simp [direction]
  have h := (reduced_quadratic hG hH isOpen_univ hj (hG₀.trans hH₀.symm) (mem_univ (0:E₄)) (fixed reflectCoords).zero_mem
    (angleInclude_mem X) (angleInclude_mem Y) (hG₀ ▸ (angular_regular hp ht).ne_zero)
    (fun a ha b hb c => by rw [hG₀]; exact parallel_frame hp ht (fixed reflectCoords).zero_mem ha hb c)
    longitudeLift₁ longitudeLift₂ (hφ.of_le (by simp)) (hψ.of_le (by simp)) hφ₀ hψ₀ hi hs hs').2
  rw [hmg.iteratedDeriv_eq 2,hmh.iteratedDeriv_eq 2,←sub_div]
  refine h.trans ?_
  simpa only [map_zero,add_zero] using angular_principal hG hH 0 angleInclude 0

end Petersen.GaugeComparison
