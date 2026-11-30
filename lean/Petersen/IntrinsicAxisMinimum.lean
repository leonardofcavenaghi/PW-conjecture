import Petersen.AxisGraphMinimum

/-! # The Appendix A axial coefficients for smooth submersion metrics on the sphere product -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open BackgroundCurvature MetricFamily SphereChart Filter Topology Metric
open scoped ContDiff

/-- Curvature of the graph plane in the actual tangent bundle, multiplied
by four for the angular basis (X,Y) in the manuscript. -/
def intrinsicAxialGraph (g : TotalMetric) (ax : Axis) {c s : ℝ} (hc : c^2+s^2=1) (v : Vec) : ℝ :=
  let x := vector ![1,v 0,0,v 1]
  let y := vector ![0,v 2,1,v 3]
  match ax with
  | .x => 4 * curvatureNumerator g (center hc) (chartChange hc x) (chartChange hc y)
  | .y => 4 * curvatureNumerator g (quarterManifold (center hc)) (yChartChange hc x) (yChartChange hc y)

/-- A single family of smooth Riemannian submersion metrics realizes the
two axial tests. Their actual local minimum curvature numerators in the
manuscript's angular basis have Taylor coefficients 0 and 1/144. -/
theorem intrinsic_axial_minima :
    ∃ g : ℝ → TotalMetric,
      (∀ᶠ q in 𝓝 (0:ℝ), ∃ b : BaseMetric, ProjectionSubmersion (g q) b ∧
        ∀ p X Y, (g q).inner p X Y = assembled (t:=1) (by norm_num) pureAmplitudes uncorrected q p X Y) ∧
      ∀ c s z (h : GenericAngle c s z) (ax : Axis),
      let hc : c^2+s^2=1 := by linarith only [h.sin_sq,h.cos_sq]
      ∃ (φ : ℝ → Vec) (r : ℝ), 0 < r ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
        (∀ᶠ q in 𝓝 0, φ q ∈ ball 0 r ∧
          IsMinOn (intrinsicAxialGraph (g q) ax hc) (closedBall 0 r) (φ q)) ∧
        deriv φ 0 = (axisPlane ax c s z).displacement ∧
        iteratedDeriv 2 (fun q => intrinsicAxialGraph (g q) ax hc (φ q)) 0 / 2 = 0 ∧
        iteratedDeriv 3 (fun q => intrinsicAxialGraph (g q) ax hc (φ q)) 0 / 6 = 1/144 := by
  classical
  let Realizes (q : ℝ) (g : TotalMetric) : Prop := ∃ b : BaseMetric, ProjectionSubmersion g b ∧
    ∀ p X Y, g.inner p X Y = assembled (t:=1) (by norm_num) pureAmplitudes uncorrected q p X Y
  have hnear : ∀ᶠ q in 𝓝 0, ∃ g, Realizes q g := by
    have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
    filter_upwards [eventually_realized (t:=1) (by norm_num) pureAmplitudes (f:=uncorrected) hf] with q hq
    obtain ⟨g,b,hp,hg,_⟩ := hq
    exact ⟨g,b,hp,hg⟩
  let g (q : ℝ) : TotalMetric := if hq : ∃ k, Realizes q k then hq.choose else Cheeger.totalMetric (t:=1) (by norm_num)
  have hg : ∀ᶠ q in 𝓝 0, Realizes q (g q) :=
    hnear.mono fun q hq => by simpa only [g,dif_pos hq] using hq.choose_spec
  refine ⟨g,hg,?_⟩
  intro c s z h ax
  dsimp only
  have hc : c^2+s^2=1 := by linarith only [h.sin_sq,h.cos_sq]
  have he : ∀ᶠ q in 𝓝 (0:ℝ), ∀ v, intrinsicAxialGraph (g q) ax hc v = 4 * axialGraph ax c s q v := by
    filter_upwards [hg] with q hq v
    obtain ⟨b,hb,hmetric⟩ := hq
    cases ax
    · exact congrArg (4*·) (intrinsic_axis_x h q _ hmetric _ _)
    · exact congrArg (4*·) (intrinsic_axis_y h q _ hmetric _ _)
  obtain ⟨φ,r,hr,h₀,hsm,hm,hd,h₂,h₃⟩ := axial_minimum_jets h ax
  have hj : (fun q => intrinsicAxialGraph (g q) ax hc (φ q)) =ᶠ[𝓝 0] fun q => 4*axialGraph ax c s q (φ q) :=
    he.mono fun q hq => hq _
  obtain ⟨u,hu,heu⟩ := axialGraph_extension h ax
  have hs : ContDiffAt ℝ ∞ (fun q => axialGraph ax c s q (φ q)) 0 :=
    (hu.contDiffAt.comp 0 (contDiffAt_id.prodMk hsm)).congr_of_eventuallyEq
      (heu.mono fun q hq => (hq (φ q)).symm)
  refine ⟨φ,r,hr,h₀,hsm,?_,hd,?_,?_⟩
  · filter_upwards [hm,he] with q hq heq
    refine ⟨hq.1,?_⟩
    intro v hv
    change intrinsicAxialGraph (g q) ax hc (φ q) ≤ intrinsicAxialGraph (g q) ax hc v
    rw [heq,heq]
    exact mul_le_mul_of_nonneg_left (hq.2 hv) (by norm_num)
  · rw [hj.iteratedDeriv_eq,iteratedDeriv_const_mul _ (hs.of_le (by decide))]
    linarith only [h₂]
  · rw [hj.iteratedDeriv_eq,iteratedDeriv_const_mul _ (hs.of_le (by decide))]
    linarith only [h₃]

end Petersen.Certificate.BackgroundJets
