import Petersen.AmplitudeJets
import Petersen.IntrinsicAxisMinimum

/-! # Homogeneous coefficients of the true minimum in the Appendix A planes -/

noncomputable section
open Filter Topology Metric Manifold
open scoped ContDiff
namespace Petersen.MetricFamily
open GaugeComparison SphereChart

abbrev AmplitudeChartRegular (g : AmplitudeSpace → TotalMetric) := ∀ r : E₄ → Total,
  ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r →
  ∃ G : AmplitudeSpace × E₄ → Form, ContDiff ℝ ∞ G ∧ ∀ v, parameterSlice G v = paramTensor (g v) r

/-- At a fixed point the intrinsic numerator is smooth in all amplitudes and
on every smoothly varying pair of vectors, including dependent pairs. -/
theorem fixed_curvature_smooth {g : AmplitudeSpace → TotalMetric} (hg : AmplitudeChartRegular g)
    (p : Total) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {v : W → AmplitudeSpace} {a b : W → E₄} (hv : ContDiff ℝ ∞ v) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (fun z => curvatureNumerator (g (v z)) p (a z) (b z)) := by
  obtain ⟨G,hG,he⟩ := hg _ (inverseChart_smooth p)
  have he' (k) : parameterSlice G k = chartMetric (g k) p := he k
  have hdet (k) : (metricMatrix (parameterSlice G k) 0).det ≠ 0 := by
    rw [he']
    exact (RotationExpansion.chartMetric_regular _ _).ne_zero
  have hfun : (fun z => curvatureNumerator (g (v z)) p (a z) (b z)) =
      fun z => coordinateCurvature (parameterSlice G (v z)) 0 (a z) (b z) := by
    funext z
    rw [curvatureNumerator,center_eq_zero,he']
  rw [hfun,contDiff_iff_contDiffAt]
  exact fun z => curvature_parameters hG hv contDiff_const ha hb z (hdet _)

end Petersen.MetricFamily
namespace Petersen.Certificate.BackgroundJets
open BackgroundCurvature MetricFamily CheegerCurvature

def axialDirection : AmplitudeSpace := ![0,0,1,1]

theorem axialDirection_spec : amplitudes axialDirection = pureAmplitudes := rfl

theorem graph_vectors : ContDiff ℝ ∞ (fun z : Vec => vector ![1,z 0,0,z 1]) ∧
    ContDiff ℝ ∞ (fun z : Vec => vector ![0,z 2,1,z 3]) := by
  constructor <;> unfold vector <;> apply ContDiff.sum <;> intro i _ <;> fin_cases i <;>
    simp <;> fun_prop

theorem axial_amplitude_smooth {g : AmplitudeSpace → TotalMetric} (hg : AmplitudeChartRegular g)
    (ax : Axis) {c s : ℝ} (h : c^2+s^2=1) :
    ContDiff ℝ ∞ (fun z : AmplitudeSpace × Vec => intrinsicAxialGraph (g z.1) ax h z.2) := by
  cases ax
  · apply contDiff_const.mul
    exact fixed_curvature_smooth hg _ contDiff_fst
      ((chartChange h).contDiff.comp (graph_vectors.1.comp contDiff_snd))
      ((chartChange h).contDiff.comp (graph_vectors.2.comp contDiff_snd))
  · apply contDiff_const.mul
    exact fixed_curvature_smooth hg _ contDiff_fst
      ((yChartChange h).contDiff.comp (graph_vectors.1.comp contDiff_snd))
      ((yChartChange h).contDiff.comp (graph_vectors.2.comp contDiff_snd))

theorem axial_metric_background {g : TotalMetric}
    (hg : ∀ p X Y, g.inner p X Y = (Cheeger.totalMetric (t:=1) zero_lt_one).inner p X Y)
    {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (v : Vec) :
    let hc : c^2+s^2=1 := by linarith only [h.sin_sq,h.cos_sq]
    intrinsicAxialGraph g ax hc v = 4 * axialGraph ax c s 0 v := by
  have he (p X Y) : g.inner p X Y = assembled (t:=1) zero_lt_one pureAmplitudes uncorrected 0 p X Y :=
    (hg _ _ _).trans (assembled_zero _ _ _ _ _ _).symm
  cases ax
  · exact congrArg (4*·) (intrinsic_axis_x h 0 g he _ _)
  · exact congrArg (4*·) (intrinsic_axis_y h 0 g he _ _)

/-- At either generic equatorial test frame, the four-parameter metric has a
single smooth minimizing graph. Its directional coefficients in every degree
are evaluations of the same continuous multilinear derivatives. -/
theorem intrinsic_amplitude_minimum {g : AmplitudeSpace → TotalMetric} (hg : AmplitudeChartRegular g)
    (h₀ : ∀ p X Y, (g 0).inner p X Y = (Cheeger.totalMetric (t:=1) zero_lt_one).inner p X Y)
    {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    let hc : c^2+s^2=1 := by linarith only [h.sin_sq,h.cos_sq]
    let u := fun (v : AmplitudeSpace) (w : Vec) => intrinsicAxialGraph (g v) ax hc w
    ∃ (φ : AmplitudeSpace → Vec) (r : ℝ), 0 < r ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
      (∀ᶠ v in 𝓝 0, φ v ∈ ball 0 r ∧ IsMinOn (u v) (closedBall 0 r) (φ v)) ∧
      ∀ (n : ℕ) (v : AmplitudeSpace), iteratedDeriv n (fun q : ℝ => u (q • v) (φ (q • v))) 0 =
        iteratedFDeriv ℝ n (fun w => u w (φ w)) 0 (fun _ => v) := by
  dsimp only
  have hc : c^2+s^2=1 := by linarith only [h.sin_sq,h.cos_sq]
  let u := fun z : AmplitudeSpace × Vec => intrinsicAxialGraph (g z.1) ax hc z.2
  have hu : ContDiff ℝ ∞ u := axial_amplitude_smooth hg ax hc
  have hz : u (0,0) = 0 := by
    change intrinsicAxialGraph _ _ _ _ = _
    rw [axial_metric_background h₀ h ax]
    change 4 * rayCurvature ax c s 0 ![1,0,0,0] ![0,0,1,0] = _
    rw [graph_background_zero h, mul_zero]
  have hb (w : Vec) : 4*graphLower c s w ≤ u (0,w) := by
    change _ ≤ intrinsicAxialGraph _ _ _ _
    rw [axial_metric_background h₀ h ax]
    exact mul_le_mul_of_nonneg_left (graph_background_lower h ax w) (by norm_num)
  apply minimum_amplitude_jets hu
  · exact .of_forall fun w hw => hz.symm ▸ (mul_pos (by norm_num) (graphLower_pos h hw)).trans_le (hb w)
  · apply normalHessian_invertible_of_growth hu
    intro w hw
    refine ⟨4*graphLower c s w,mul_pos (by norm_num) (graphLower_pos h hw),.of_forall fun q => ?_⟩
    rw [hz,sub_zero]
    calc 4*graphLower c s w*q^2 = 4*graphLower c s (q • w) := by rw [graphLower_smul]; ring
         _ ≤ _ := hb _

end Petersen.Certificate.BackgroundJets
