import Petersen.TiltedReflection
import Petersen.PureDLongitude

/-! # The pure one-amplitude reduced quadratics on the entire equatorial torus -/

noncomputable section
namespace Petersen.GaugeComparison
open AngularChart AngularVariation FlatCoordinates Background Antipodal LocalComparison Perturbation MetricFamily
open Filter Topology Metric
open scoped ContDiff Matrix

/-- At the north axis the true pure-c graph has zero curvature at its
minimizing plane throughout a neighborhood of the deformation origin. -/
theorem pureC_longitude_minimum {P : Background.Total} (hp : Equatorial P ez) {t : ℝ} (ht : 0<t)
    (hgen : (P.1 ⬝ᵥ P.2)^2<1) (c : ℝ) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) {G : Family} (hG : ContDiff ℝ ∞ G)
    (hg : ChartRealizes hp ht (pureC c) f G) :
    ∃ r : ℝ, 0<r ∧ longitudeMinimum G r =ᶠ[𝓝 0] fun _ => 0 := by
  obtain ⟨u,hu,he⟩ := graph_smooth_germ hG 0 (angleInclude X) (angleInclude Y) longitudeLift₁ longitudeLift₂
    (hg.background ▸ (angular_regular hp ht).ne_zero)
  change ∀ᶠ s in 𝓝 0,∀ n,u (s,n)=longitudeGraph G (s,n) at he
  have hz (n : E₄) : u (0,n)=normalGraph (metricField P ez t) 0 longitudeX longitudeY n := by
    rw [he.self_of_nhds,longitudeGraph_apply,hg.background]; rfl
  obtain ⟨growth,global⟩ := DiagonalAxes.growth_and_global hp ht hgen
  have hH := normalHessian_invertible_of_growth hu 0 (fun n hn => by simpa only [hz] using growth.quadratic n hn)
  have hstrict : ∀ᶠ n : E₄ in 𝓝 0, n≠0 → u (0,0)<u (0,n) :=
    .of_forall fun n hn => by simpa only [hz] using global n hn
  have hstat : ∀ᶠ s : ℝ in 𝓝 0, u (s,0)=0 ∧ fderiv ℝ (fun z => u (s,z)) 0=0 := by
    filter_upwards [he,hg,eventually_vert_positive ht (pureC c) hf] with s he hr hs
    let k := smoothTotal ht (pureC c) f s hf hs
    have hslice : slice G s=paramTensor k (sphereParam hp) :=
      funext fun x => funext fun U => funext fun W =>
        (hr x U W).trans (smoothTotal_assembled _ _ _ _ _ hs _ _ _).symm
    obtain ⟨hzero,_,hgrad⟩ := pureC_flat_stationary ht c f s hf hχ hs hp 0 longitudeX longitudeY
    have e (z : E₄) : u (s,z)=coordinateCurvature (paramTensor k (sphereParam hp)) 0
        (longitudeX,z.1) (longitudeY,z.2) := by rw [he,longitudeGraph_apply,hslice]
    exact ⟨(e 0).trans hzero,(congrArg (fun H : E₄ → ℝ => fderiv ℝ H 0) (funext e)).trans hgrad⟩
  obtain ⟨r,hr,hm⟩ := persistent_central_minimum hu 0 hstrict hH (hstat.mono fun _ h => h.2)
  refine ⟨r,hr,?_⟩
  filter_upwards [hm,he,hstat] with s hm he hz
  apply IsLeast.csInf_eq
  refine ⟨⟨0,mem_closedBall_self hr.le,(he 0).symm.trans hz.1⟩,?_⟩
  rintro _ ⟨z,hz',rfl⟩
  exact (hz.1.symm.le.trans (hm hz')).trans_eq (he z)

end Petersen.GaugeComparison

namespace Petersen.MixedHalfTurn
open Background AngularChart AngularVariation MetricFamily Perturbation GaugeComparison Filter Topology
open scoped ContDiff Matrix

/-- Both squared-amplitude coefficients vanish on the entire physical
torus, with the same result at diagonal and antipodal phases. -/
theorem pure_north_zero {t : ℝ} (ht : 0<t) (c d : ℝ) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (v : Angle) :
    tiltedQuadratic ht ![0,0,c,0] hf 0 v=0 ∧ tiltedQuadratic ht ![0,0,0,d] hf 0 v=0 := by
  have cont (w : AmplitudeSpace) : Continuous (fun z => tiltedQuadratic ht w hf 0 z) :=
    ((tiltedQuadratic_smooth ht w hf).comp (contDiff_const.prodMk contDiff_id)).continuous
  apply dense_genericPhase.induction (P:=fun z => tiltedQuadratic ht ![0,0,c,0] hf 0 z=0 ∧ tiltedQuadratic ht ![0,0,0,d] hf 0 z=0) _ ((isClosed_eq (cont _) continuous_const).inter (isClosed_eq (cont _) continuous_const)) v
  intro z hz
  have hp : Equatorial (points 0 z) ez := by simpa only [axis_zero] using equatorial 0 z
  obtain ⟨G,hG,hg⟩ := exists_angular_realization hp ht (pureC c) hf
  obtain ⟨r,hr,hzero⟩ := pureC_longitude_minimum hp ht (points_generic 0 z hz) c hf hχ hG hg
  have hg' : ChartRealizes (equatorial 0 z) ht (pureC c) f G := by simpa only [axis_zero] using hg
  have hC := (actualMinimum_realizes ht hf r 0 z hg').trans hzero
  obtain ⟨J,hJ,hj⟩ := exists_angular_realization hp ht (pureCD 0 d) hf
  have hj' : ChartRealizes (equatorial 0 z) ht (pureCD 0 d) f J := by simpa only [axis_zero] using hj
  have hD := pureD_longitude_zero hp ht (points_generic 0 z hz) d hf hJ hj hr
  constructor
  · rw [tiltedQuadratic_actual ht _ hf _ _ hz hr]
    exact (congrArg (·/2) (hC.iteratedDeriv_eq 2)).trans (by simp)
  · rw [tiltedQuadratic_actual ht _ hf _ _ hz hr]
    exact (congrArg (·/2) ((actualMinimum_realizes ht hf r 0 z hj').iteratedDeriv_eq 2)).trans hD

end Petersen.MixedHalfTurn
