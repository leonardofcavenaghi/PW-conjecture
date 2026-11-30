import Petersen.RotationReferenceField
import Petersen.AngularBackgroundPlane

/-! # A stationary zero plane of the actual rotating pullback metric -/

noncomputable section
open Manifold Filter Topology
open scoped ContDiff
namespace Petersen.RotationExpansion
open SphereChart FlatCoordinates GaugeComparison
local notation "T" => Background.Total
local notation "V" => Background.Vec

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- At every positive Cheeger time, each angular plane has a C¹ continuation
as a stationary zero plane for the actual variable-rotation pullback. This
works in the graph chart of any complement of its tangent plane. -/
theorem sphere_rotation_zero_plane {t : ℝ} (ht : 0<t) (L : T → V) (hL : ContDiff ℝ ∞ L) (p : Total) (b : V)
    (hb : Background.Equatorial (Cheeger.ambientPoint p) b) (X Y : E₄)
    (hX : X ∈ angularTangent p b) (hY : Y ∈ angularTangent p b)
    (C : Submodule ℝ E₄) (hC : IsCompl C (angularTangent p b)) :
    let v := fun r : ℝ × (C × C) => coordinateCurvature (rotatingChart L ht p r.1) 0
      (X+r.2.1.val) (Y+r.2.2.val)
    ∃ (ψ : ℝ → C × C), ψ 0 = 0 ∧ ContDiffAt ℝ 1 ψ 0 ∧ ∀ᶠ s in 𝓝 0,
      normalDifferential v (s,ψ s) = 0 ∧ v (s,ψ s) = 0 ∧ ∀ z, 0 ≤ v (s,z) := by
  let Q : E₄ →L[ℝ] C := (C.projectionOnto (angularTangent p b) hC).toContinuousLinearMap
  let I : C →L[ℝ] E₄ := C.subtypeL
  have hQI : Q.comp I = ContinuousLinearMap.id ℝ C := ContinuousLinearMap.ext (C.projectionOnto_apply_left hC)
  have hker (v : E₄) : Q v = 0 ↔ v ∈ angularTangent p b := C.projectionOnto_apply_eq_zero_iff hC
  let G := chartField (Cheeger.totalMetric ht) p
  have hG := chartField_smooth (Cheeger.totalMetric ht) p
  have hsy (y a b : E₄) : G y a b = G y b a := by
    let e := (extChartAt totalModel p).symm
    let D := mfderiv 𝓘(ℝ,E₄) totalModel e y
    exact (Cheeger.totalMetric ht).symm (e y) (D a) (D b)
  have hpos (a b : E₄) : 0 ≤ coordinateCurvature (tensor G) 0 a b := by
    change 0 ≤ coordinateCurvature (tensor (chartField _ p)) 0 a b
    rw [chartCurvature_eq]; exact BackgroundTime.intrinsic_nonneg ht p a b
  obtain ⟨F,hF,hF₀,hid,hrep⟩ := reference_field hL ht p
  let H := pullField G F
  have hmap : ∀ᶠ s in 𝓝 0, ContDiff ℝ ∞ (fun y => F (s,y)) ∧ F (s,0) = 0 ∧
      ∀ a b, (fun y => slice H s y a b) =ᶠ[𝓝 0] fun y => ChartCurvature.pull (fun z => F (s,z)) G y a b :=
    hF₀.mono fun s hs => ⟨hF.comp (contDiff_const.prodMk contDiff_id),hs,fun a b => by
      rw [show slice H s = _ from pullField_slice hF G s]⟩
  have hJ : ContDiffAt ℝ 1 (fun s => fderiv ℝ (fun y => F (s,y)) 0) 0 := by
    simp only [movingDerivative_eq hF]
    exact ((movingDerivative_smooth hF).comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr (le_top (a := (1:ℕ∞))))
  obtain ⟨ψ,hψ₀,hψ,hs⟩ := stationary_pullback_zero (pullField_smooth hG hF) hG hsy 0 X Y
    (chartMetric_regular (Cheeger.totalMetric ht) p) Q I hQI ((hker _).2 hX) ((hker _).2 hY) hpos
    (fun a w ha hb' => angular_zero ht p b hb ((hker _).1 ha) ((hker _).1 hb'))
    (fun s y => F (s,y)) hmap hJ hid
  let v := fun r : ℝ × (C × C) => coordinateCurvature (rotatingChart L ht p r.1) 0
    (X+r.2.1.val) (Y+r.2.2.val)
  let u := graphCurvature H 0 X Y (graphFirst I) (graphSecond I)
  have he : ∀ᶠ s in 𝓝 0, ∀ z : C × C, u (s,z) = v (s,z) := by
    filter_upwards [hrep] with s h
    intro z
    exact curvature_germ (fun a b => h.mono fun y hy => hy a b) _ _
  refine ⟨ψ,hψ₀,hψ,?_⟩
  filter_upwards [hs,he.eventually_nhds] with s h he
  have heg : u =ᶠ[𝓝 (s,ψ s)] v :=
    ((continuous_fst.continuousAt : ContinuousAt (Prod.fst : ℝ × (C × C) → ℝ) _).tendsto.eventually he).mono
      fun y hy => hy y.2
  have hd : normalDifferential u (s,ψ s) = normalDifferential v (s,ψ s) := by
    simp only [normalDifferential,heg.fderiv_eq]
  exact ⟨hd ▸ h.1,(he.self_of_nhds _).symm.trans h.2.1,fun z => (h.2.2 z).trans_eq (he.self_of_nhds z)⟩

end Petersen.RotationExpansion
