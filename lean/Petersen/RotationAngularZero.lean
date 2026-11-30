import Petersen.ParameterizedReference
import Petersen.AngularBackgroundPlane

/-! # The stationary zero competitor in parallel angular coordinates -/

noncomputable section
open Manifold Filter Topology
open scoped ContDiff
namespace Petersen.RotationExpansion
open SphereChart FlatCoordinates GaugeComparison
local notation "T" => Background.Total
local notation "V" => Background.Vec

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

/-- The differential of the longitude/latitude parametrization identifies its angular coordinate directions with the geometric angular tangent directions. -/
theorem angular_image {P : T} {b : V} (hb : Background.Equatorial P b) {x : E₄}
    (hx : x ∈ fixed AngularChart.reflectCoords) :
    mfderiv 𝓘(ℝ,E₄) totalModel (AngularChart.sphereParam hb) 0 x ∈ angularTangent (AngularChart.sphereParam hb 0) b := by
  obtain ⟨u,v⟩ := x
  obtain rfl : v = 0 := (AngularChart.fixed_iff _).1 hx
  apply Background.mem_angularPlane.mpr
  refine ⟨u 0,u 1,?_⟩
  rw [AngularChart.sphereParam_ambient]
  exact (AngularChart.angular_differential hb 0 u).symm.trans (AngularChart.sphereParam_differential hb 0 (u,0)).symm

/-- For the reference rotation in the chart with parallel angular frame, a
C¹ branch attains the exact minimum zero in the full plane graph. -/
theorem angular_rotation_zero_plane {t : ℝ} (ht : 0<t) (L : T → V) (hL : ContDiff ℝ ∞ L)
    {P : T} {b : V} (hb : Background.Equatorial P b) (X Y : E₄)
    (hX : X ∈ fixed AngularChart.reflectCoords) (hY : Y ∈ fixed AngularChart.reflectCoords)
    (C : Submodule ℝ E₄) (hC : IsCompl C (fixed AngularChart.reflectCoords)) :
    let v := fun r : ℝ × (C × C) => coordinateCurvature (rotatingParam L ht (AngularChart.sphereParam hb) r.1) 0
      (X+r.2.1.val) (Y+r.2.2.val)
    ∃ (ψ : ℝ → C × C), ψ 0 = 0 ∧ ContDiffAt ℝ 1 ψ 0 ∧ ∀ᶠ s in 𝓝 0,
      normalDifferential v (s,ψ s) = 0 ∧ v (s,ψ s) = 0 ∧ ∀ z, 0 ≤ v (s,z) := by
  let r := AngularChart.sphereParam hb
  let p := r 0
  let D : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel r 0
  have hD : D.IsInvertible := AngularChart.sphereParam_regular hb 0
  obtain ⟨A,hA⟩ := hD
  have htor : Background.Equatorial (Cheeger.ambientPoint p) b := by
    change Background.Equatorial (Cheeger.ambientPoint (AngularChart.sphereParam hb 0)) b
    rw [AngularChart.sphereParam_ambient]
    exact AngularChart.equatorial_param hb 0
  let Q : E₄ →L[ℝ] C := (C.projectionOnto (fixed AngularChart.reflectCoords) hC).toContinuousLinearMap
  let I : C →L[ℝ] E₄ := C.subtypeL
  have hQI : Q.comp I = ContinuousLinearMap.id ℝ C := ContinuousLinearMap.ext (C.projectionOnto_apply_left hC)
  have hker (v : E₄) : Q v = 0 ↔ v ∈ fixed AngularChart.reflectCoords := C.projectionOnto_apply_eq_zero_iff hC
  have htan (v : E₄) (hv : Q v = 0) : A v ∈ angularTangent p b := by
    change A.toContinuousLinearMap v ∈ angularTangent p b
    rw [hA]
    exact angular_image hb ((hker _).1 hv)
  let G := chartField (Cheeger.totalMetric ht) p
  have hG := chartField_smooth (Cheeger.totalMetric ht) p
  have hsy (y a b : E₄) : G y a b = G y b a := by
    let e := (extChartAt totalModel p).symm
    let D := mfderiv 𝓘(ℝ,E₄) totalModel e y
    exact (Cheeger.totalMetric ht).symm (e y) (D a) (D b)
  have hpos (a b : E₄) : 0 ≤ coordinateCurvature (tensor G) 0 a b := by
    change 0 ≤ coordinateCurvature (tensor (chartField _ p)) 0 a b
    rw [chartCurvature_eq]; exact BackgroundTime.intrinsic_nonneg ht p a b
  obtain ⟨F,hF,hF₀,hFr,hrep⟩ := parametrized_reference hL ht r (AngularChart.sphereParam_smooth hb)
  let H := pullField G F
  obtain ⟨ψ,hψ₀,hψ,hs⟩ := stationary_pullback_frame hG hsy X Y (chartMetric_regular (Cheeger.totalMetric ht) p)
    Q I hQI ((hker _).2 hX) ((hker _).2 hY) A hpos
    (fun a w ha hw => angular_zero ht p b htor (htan _ ha) (htan _ hw))
    F hF hF₀ (hFr.trans hA.symm)
  let v := fun r : ℝ × (C × C) => coordinateCurvature (rotatingParam L ht (AngularChart.sphereParam hb) r.1) 0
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
