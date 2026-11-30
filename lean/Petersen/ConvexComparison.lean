import Petersen.ConvexSum
import Petersen.ActualAngularQuadratic

/-! # Fixed-plane curvature of an affine metric path

The second coefficient on a fixed tangent frame is the principal curvature
of the second metric coefficient plus a contraction involving only the first
connection variation. An affine path has only the contraction. Moving the
plane to its stationary graph is a separate step. Under its jet and
nondegeneracy hypotheses, `GaugeComparison.reduced_quadratic` compares two
such moving graphs, including their first-order velocities.
-/

noncomputable section
namespace Petersen.GaugeComparison
open Certificate LocalComparison FlatCoordinates
open scoped ContDiff Matrix

/-- The quadratic connection term in the fixed-plane curvature numerator.
The inverse metric is that of the background and the Christoffel symbols use
the first metric variation. -/
def connectionQuadratic (g h : ChartTensor) (x X Y : E₄) : ℝ :=
  let C := fun U V i => christoffel h x U V (coordBasis i)
  ∑ i, ∑ j, (metricMatrix g x)⁻¹ i j * (C X Y i * C X Y j - C X X i * C Y Y j)

/-- Fixed-frame second Taylor coefficient at a background frame for which the
three Christoffel covectors vanish at the point. -/
theorem fixed_second_coefficient {G : Family} (hg : ContDiff ℝ ∞ G) (x X Y : E₄)
    (hn : (metricMatrix (slice G 0) x).det ≠ 0)
    (hp : ∀ Z, christoffel (slice G 0) x X Y Z=0 ∧ christoffel (slice G 0) x X X Z=0 ∧
      christoffel (slice G 0) x Y Y Z=0) :
    iteratedDeriv 2 (fun s => coordinateCurvature (slice G s) x X Y) 0 / 2 =
      principalCurvature (slice (timeD (timeD G)) 0) x X Y / 2 +
        connectionQuadratic (slice G 0) (slice (timeD G) 0) x X Y := by
  let inputs := smooth_inputs hg x X Y hn
  let D := (smoothData inputs).map taylor
  have hxy (i : FrameIndex) : PowerSeries.coeff 0 (D.xy i)=0 := by
    simpa [D,CurvatureData.map,smoothData] using (hp (coordBasis i)).1
  have hxx (i : FrameIndex) : PowerSeries.coeff 0 (D.xx i)=0 := by
    simpa [D,CurvatureData.map,smoothData] using (hp (coordBasis i)).2.1
  have hyy (i : FrameIndex) : PowerSeries.coeff 0 (D.yy i)=0 := by
    simpa [D,CurvatureData.map,smoothData] using (hp (coordBasis i)).2.2
  have h := (coordinateCurvature_coeff inputs 2).trans (quadratic_at_parallel_frame D hxy hxx hyy)
  have hP := (Expression.principal X Y).parameter_second hg 0 x
  simp only [Expression.principal_eval] at hP
  have hC (U V Z : E₄) := (gamma_deriv hg 0 x U V Z).deriv
  simpa [connectionQuadratic,D,CurvatureData.map,smoothData,taylor_coeff,hP,hC] using h

/-- On the ray `g+s h`, the entire fixed-frame second coefficient is the
connection term above. A convex interpolation takes `h` to be the difference
of its endpoint metrics. -/
theorem affine_fixed_second (g h : MetricField) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (x X Y : E₄) (hn : (metricMatrix (tensor g) x).det ≠ 0)
    (hp : ∀ Z, christoffel (tensor g) x X Y Z=0 ∧ christoffel (tensor g) x X X Z=0 ∧
      christoffel (tensor g) x Y Y Z=0) :
    iteratedDeriv 2 (fun s => coordinateCurvature (slice (rawMetric g h) s) x X Y) 0 / 2 =
      connectionQuadratic (tensor g) (tensor h) x X Y := by
  have hs := rawMetric_smooth hg hh
  have hzero : slice (timeD (timeD (rawMetric g h))) 0=0 := by
    funext a U V
    have e := (Expression.entry U V).parameter_second hs 0 a
    change iteratedDeriv 2 (fun s : ℝ => g a U V + s*h a U V) 0 =
      slice (timeD (timeD (rawMetric g h))) 0 a U V at e
    change slice (timeD (timeD (rawMetric g h))) 0 a U V = 0
    rw [←e]
    simp [iteratedDeriv_succ]
  have H := fixed_second_coefficient hs x X Y (by rwa [rawMetric_zero]) (by rwa [rawMetric_zero])
  have hz (U : E₄) : direction U (fun _ => 0) = fun _ => 0 := by
    funext a
    simp [direction]
  simpa [rawMetric_first hg hh,hzero,principalCurvature,hz,direction] using H

end Petersen.GaugeComparison
