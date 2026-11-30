import Petersen.AngularAxis

/-! # Reduced curvature in the angular chart by comparison to actual rotations -/

noncomputable section
open Manifold Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularVariation FlatCoordinates AngularChart RotationExpansion
local notation "T" => Background.Total
local notation "V" => Background.Vec

theorem angular_regular {P : T} {b : V} (hb : Background.Equatorial P b) {t : ℝ} (ht : 0<t) :
    IsUnit (metricMatrix (tensor (metricField P b t)) 0).det := by
  let r := sphereParam hb
  let J : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel r 0
  have hJ : J.IsInvertible := sphereParam_regular hb 0
  obtain ⟨A,hA⟩ := hJ
  have he (u v : E₄) : metricField P b t 0 u v = (Cheeger.totalMetric ht).inner (r 0) (J u) (J v) :=
    actual_metric hb ht 0 u v
  apply field_matrix_regular
  · intro u v; rw [he,he]; apply (Cheeger.totalMetric ht).symm
  · intro u hu
    rw [he]
    apply (Cheeger.totalMetric ht).pos
    change J u ≠ 0
    rw [←hA]
    exact fun he => hu (A.injective (he.trans A.map_zero.symm))

/-- Equation (24) at the center of an arbitrary actual angular chart. The
stationary branch for the rotating reference, its zero minimum, the parallel
angular symbols, and nondegeneracy of the ambient metric are all derived. -/
theorem reduced_in_angular_chart {P : T} {b : V} (hb : Background.Equatorial P b) {t : ℝ} (ht : 0<t)
    {G : Family} (hg : ContDiff ℝ ∞ G) (hbg : slice G 0 = tensor (metricField P b t))
    {u : V} {D : Angle →L[ℝ] V} {L : T → V} (hL : ContDiff ℝ ∞ L)
    (haff : ∀ᶠ q in 𝓝 (0:Angle), L (torusPoint P b q) = u+D q ∧
      ∀ W : Angle, fderiv ℝ L (torusPoint P b q) (Background.angular (torusPoint P b q) b W.1 W.2) = D W)
    {Ω : Set E₄} (hΩ : IsOpen Ω) (hx : (0:E₄) ∈ Ω)
    (hj : LocalComparison.VanishingJets (fixed reflectCoords) Ω (slice (firstDifference G (angularRotation L P b t)) 0))
    (C : Submodule ℝ E₄) (hC : IsCompl C (fixed reflectCoords)) {φ : ℝ → C × C}
    (hφ : ContDiffAt ℝ 1 φ 0) (hφ₀ : φ 0 = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ (fun z => graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL) (0,z))) 0))
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential (graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL)) (s,φ s) = 0) :
    let Δ := fun U W => angularCoefficient G 0 angleInclude U W - gramEntry (torusPoint P b) D ht U W
    iteratedDeriv 2 (fun s => graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL) (s,φ s)) 0 / 2 = operator (Δ X X) (Δ Y Y) (Δ X Y) 0 := by
  let H := angularRotation L P b t
  have hh := angularRotation_smooth hL P b ht
  obtain ⟨ψ,hψ₀,hψ,hmin⟩ := angularRotation_stationary ht L hL hb (angleInclude X) (angleInclude Y)
    (angleInclude_mem _) (angleInclude_mem _) C hC
  have hz : (0:E₄)+angleInclude (0:Angle) = 0 := by simp
  have hpos : (metricMatrix (slice G 0) 0).det ≠ 0 := hbg ▸ (angular_regular hb ht).ne_zero
  have he := reduced_rotation hg hh 0 angleInclude 0 hΩ hj (hbg.trans (angularRotation_base hL P b ht).symm)
    (hz.symm ▸ hx) (hz.symm ▸ (fixed reflectCoords).zero_mem) (angleInclude_mem _) (angleInclude_mem _)
    (hz.symm ▸ hpos) (fun v hv w hw n => by rw [hz,hbg]; exact parallel_frame hb ht (fixed reflectCoords).zero_mem hv hw n)
    (graphFirst C.subtypeL) (graphSecond C.subtypeL) hφ hψ hφ₀ hψ₀ (hz.symm ▸ hinj) (hz.symm ▸ hs)
    (by rw [hz]; exact hmin.mono (fun _ h => h.1))
    (by rw [hz]; filter_upwards [hmin] with s h; exact ⟨h.2.2 _,ψ s,le_rfl,h.2.1⟩)
    ht (torusPoint P b) b u D (fun q => equatorial_param hb (angleVector q)) L (by
      filter_upwards [haff] with q hq
      refine ⟨hL.differentiable (by simp) _,hq.1,hq.2,fun U W => ?_⟩
      apply Filter.Eventually.of_forall; intro s
      simp only [zero_add]
      rw [angularRotation_apply hL _ _ ht]
      change pullback _ _ _ (fderiv ℝ (param P b) (angleVector q,0) (angleVector U,0))
        (fderiv ℝ (param P b) (angleVector q,0) (angleVector W,0)) _ = _
      rw [angular_differential hb,angular_differential hb]
      rfl)
  simpa only [hz] using he

end Petersen.GaugeComparison
