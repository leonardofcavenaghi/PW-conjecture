import Petersen.GaugeZeroGraph
import Petersen.AngularBackgroundPlane
import Petersen.CoordinateChange

/-! # Intrinsic curvature in a fixed chart at a moving evaluation point -/

noncomputable section
namespace Petersen
open Manifold Filter Topology SphereChart FlatCoordinates
open scoped ContDiff

def paramTensor (g : TotalMetric) (r : E₄ → Total) : ChartTensor := fun y a b =>
  let D := mfderiv 𝓘(ℝ,E₄) totalModel r y
  g.inner (r y) (D a) (D b)

/-- A smooth parametrization with invertible derivative computes intrinsic
curvature at any point of its regular locus. -/
theorem intrinsic_in_param (g : TotalMetric) {r : E₄ → Total} (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r)
    (x : E₄) (hi : (mfderiv 𝓘(ℝ,E₄) totalModel r x).IsInvertible) (a b : E₄) :
    coordinateCurvature (paramTensor g r) x a b = curvatureNumerator g (r x)
      (mfderiv 𝓘(ℝ,E₄) totalModel r x a) (mfderiv 𝓘(ℝ,E₄) totalModel r x b) := by
  let p := r x
  let e := extChartAt totalModel p
  have hdom : ∀ᶠ y in 𝓝 x, r y ∈ e.source := hr.continuous.continuousAt.tendsto.eventually
    ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  have hreg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (e ∘ r) y := hdom.mono fun y hy =>
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (I := totalModel) (n := ∞)
      (by rwa [←extChartAt_source (I := totalModel) p])).comp y (hr y))
  obtain ⟨F,hF,he⟩ := RotationExpansion.smooth_extension (e ∘ r) x hreg
  have hctr : F x = 0 := he.eq_of_nhds.trans (center_eq_zero p)
  have hcomp : e.symm ∘ F =ᶠ[𝓝 x] r := by
    filter_upwards [he,hdom] with y hey hy
    change e.symm (F y) = r y
    rw [hey]; exact e.left_inv hy
  have hD : fderiv ℝ F x = mfderiv 𝓘(ℝ,E₄) totalModel r x := by
    rw [he.fderiv_eq,←mfderiv_eq_fderiv]
    have he' : MDifferentiableAt totalModel 𝓘(ℝ,E₄) e (r x) :=
      (contMDiffAt_extChartAt (I:=totalModel) (n:=∞) (x:=p)).mdifferentiableAt (by simp)
    rw [mfderiv_comp x he' (hr.mdifferentiable (by simp) x)]
    change (mfderiv totalModel 𝓘(ℝ,E₄) (extChartAt totalModel p) p).comp _ = _
    rw [mfderiv_extChartAt_self]; rfl
  let G := chartField g p
  have hfield (v w : E₄) : (fun y => paramTensor g r y v w) =ᶠ[𝓝 x] fun y => ChartCurvature.pull F G y v w := by
    filter_upwards [hcomp.eventuallyEq_nhds] with y hy
    have d := hy.mfderiv_eq (I := 𝓘(ℝ,E₄)) (I' := totalModel)
    rw [mfderiv_comp y ((inverseChart_smooth p).mdifferentiable (by simp) _) (hF.contMDiff.mdifferentiable (by simp) _),
      mfderiv_eq_fderiv] at d
    change g.inner (r y) _ _ = g.inner (e.symm (F y)) _ _
    rw [←d,←hy.eq_of_nhds]
    rfl
  obtain ⟨L,hL⟩ := hi
  have hsym (y v w : E₄) : G y v w = G y w v := g.symm _ _ _
  have hdet : IsUnit (metricMatrix (tensor G) (F x)).det := by
    rw [hctr]
    exact RotationExpansion.chartMetric_regular g p
  rw [GaugeComparison.curvature_germ hfield,ChartCurvature.curvature_change hF (chartField_smooth g p) hsym x L
    (hD.trans hL.symm) hdet,hctr,RotationExpansion.chartCurvature_eq]
  rw [← hL]
  rfl

end Petersen
