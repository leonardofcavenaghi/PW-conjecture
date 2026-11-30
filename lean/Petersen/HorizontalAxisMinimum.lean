import Petersen.HorizontalAxisChart
import Petersen.PureAxialCubic

/-! # The reduced curvature as a homogeneous polynomial in c and the axis vector -/

noncomputable section
namespace Petersen.HorizontalAxis
open BackgroundCurvature Certificate Certificate.BackgroundJets MetricFamily GaugeComparison SphereChart Manifold Filter Topology Metric
open scoped ContDiff
local notation "N" => Certificate.Vec

def graph {t : ℝ} (ht : 0<t) (r : E₄ → Petersen.Total) (a : Parameters) (v : N) :=
  4*coordinateCurvature (parameterSlice (chart ht r) a) 0 (vector ![1,v 0,0,v 1]) (vector ![0,v 2,1,v 3])

private theorem chart_at_zero {t : ℝ} (ht : 0<t) (r : E₄ → Petersen.Total) (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r) :
    parameterSlice (chart ht r) 0 = paramTensor (Cheeger.totalMetric ht) r := by
  let f := uncorrected
  have hf : SmoothCorrections f := by constructor <;> exact contMDiff_const
  have hp : FamilyPositive ht ⟨0,0,0,0⟩ f 0 := fun p => vert_zero_positive ht _ (f:=f) p
  have he := chart_ex ht 0 0 0 r hr hf (fun _ => rfl) hp
  simp only [zero_mul,zero_smul,Prod.mk_zero_zero] at he
  refine he.trans (funext fun x => funext fun X => funext fun Y => ?_)
  exact (smoothTotal_assembled _ _ _ _ hf hp _ _ _).trans (assembled_zero _ _ _ _ _ _)

theorem graph_extension {t : ℝ} (ht : 0<t) (r : E₄ → Petersen.Total) (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r)
    (hdet : (metricMatrix (paramTensor (Cheeger.totalMetric ht) r) 0).det ≠ 0) :
    ∃ u : Parameters × N → ℝ, ContDiff ℝ ∞ u ∧ ∀ᶠ a in 𝓝 0, ∀ v, u (a,v)=graph ht r a v := by
  obtain ⟨F,hF,he⟩ := chart_germ ht r hr 0
  have hM : Continuous (fun a => (metricMatrix (parameterSlice F a) 0).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact ((((hF.comp (contDiff_id.prodMk (contDiff_const (c:=(0:E₄))))).clm_apply (contDiff_const (c:=coordBasis i))).clm_apply
      (contDiff_const (c:=coordBasis j))).continuous)
  have h₀ : (metricMatrix (parameterSlice F 0) 0).det ≠ 0 := by
    have hf₀ : metricMatrix (parameterSlice F 0) 0=metricMatrix (parameterSlice (chart ht r) 0) 0 := by
      ext i j; exact congrArg (fun L : Form => L (coordBasis i) (coordBasis j)) he.eq_of_nhds
    rwa [hf₀,chart_at_zero ht r hr]
  obtain ⟨σ,hσ,hid,hpos⟩ := bounded_parameters (U:={a | (metricMatrix (parameterSlice F a) 0).det≠0})
    (hM.continuousAt.eventually_ne h₀)
  let u (p : Parameters × N) := 4*coordinateCurvature (parameterSlice F (σ p.1)) 0
    (vector ![1,p.2 0,0,p.2 1]) (vector ![0,p.2 2,1,p.2 3])
  have hu : ContDiff ℝ ∞ u := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact contDiffAt_const.mul (curvature_parameters hF (hσ.comp contDiff_fst) contDiff_const
      (graph_vectors.1.comp contDiff_snd) (graph_vectors.2.comp contDiff_snd) p (hpos _))
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_nhds_prod_iff.mp he
  refine ⟨u,hu,?_⟩
  filter_upwards [hid,hA] with a ha haA v
  dsimp only [u,graph]
  rw [show σ a=a from ha]
  apply congrArg (4*·)
  apply curvature_germ
  intro X Y
  filter_upwards [hB] with x hx
  exact congrArg (fun L : Form => L X Y) (hAB (Set.mk_mem_prod haA hx))

theorem axis_graph_background {a b z : ℝ} (h : GenericAngle a b z) (v : N) :
    let hc : a^2+b^2=1 := by linarith only [h.sin_sq,h.cos_sq]
    graph (t:=1) zero_lt_one (param hc) 0 v = 4*axialGraph .x a b 0 v := by
  have hc : a^2+b^2=1 := by linarith only [h.sin_sq,h.cos_sq]
  dsimp only
  rw [graph,chart_at_zero _ _ (param_smooth hc)]
  have he : paramTensor (Cheeger.totalMetric (t:=1) zero_lt_one) (param hc) =
      FlatCoordinates.tensor (field (Cheeger.totalMetric (t:=1) zero_lt_one) hc) := by
    funext x u w
    exact (field_actual _ hc x u w).symm
  rw [he,field_pull,radial_curvature_in_frame]
  exact axial_metric_background (fun _ _ _ => rfl) h .x v

/-- On the reference chart, the same true normal minimizer varies smoothly
in c and the Cartesian rotation vector. Its Taylor coefficients along every
amplitude ray are homogeneous forms. -/
theorem axis_vector_minimum {a b z : ℝ} (h : GenericAngle a b z) :
    let hc : a^2+b^2=1 := by linarith only [h.sin_sq,h.cos_sq]
    let K := graph (t:=1) zero_lt_one (param hc)
    ∃ (φ : Parameters → N) (r : ℝ), 0<r ∧ φ 0=0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
      (∀ᶠ w in 𝓝 0, IsMinOn (K w) (closedBall 0 r) (φ w)) ∧
      ∀ (n : ℕ) (v : Parameters), iteratedDeriv n (fun q : ℝ => K (q • v) (φ (q • v))) 0 =
        iteratedFDeriv ℝ n (fun w => K w (φ w)) 0 (fun _ => v) := by
  dsimp only
  have hc : a^2+b^2=1 := by linarith only [h.sin_sq,h.cos_sq]
  let r := param hc
  let K := graph (t:=1) zero_lt_one r
  let g := Cheeger.totalMetric (t:=1) zero_lt_one
  have hinv : (mfderiv 𝓘(ℝ,E₄) totalModel r 0).IsInvertible :=
    ⟨chartChange hc,(radialParam_framed_derivative (center hc) (chartChange hc)).symm⟩
  have hdet : (metricMatrix (paramTensor g r) 0).det≠0 := by
    have eqn : paramTensor g r = FlatCoordinates.tensor (field g hc) := funext fun x =>
      funext fun u => funext fun v => (field_actual g hc x u v).symm
    rw [eqn]
    apply (RotationExpansion.field_matrix_regular (field g hc) 0 (fun u w => by rw [field_actual,field_actual,g.symm]) _).ne_zero
    intro u hu
    rw [field_actual]
    apply g.pos
    obtain ⟨L,hL⟩ := hinv
    change mfderiv 𝓘(ℝ,E₄) totalModel r 0 u≠0
    rw [←hL]; exact L.map_ne_zero_iff.mpr hu
  obtain ⟨u,hu,he⟩ := graph_extension (t:=1) zero_lt_one r (param_smooth hc) hdet
  have hzero : u (0,0)=0 := by
    rw [he.self_of_nhds,axis_graph_background h]
    change 4*rayCurvature .x a b 0 ![1,0,0,0] ![0,0,1,0]=0
    rw [graph_background_zero h,mul_zero]
  have hb (w : N) : 4*graphLower a b w ≤ u (0,w) := by
    rw [he.self_of_nhds,axis_graph_background h]
    exact mul_le_mul_of_nonneg_left (graph_background_lower h .x w) (by norm_num)
  obtain ⟨φ,R,hR,hφ,hsm,hm,hjets⟩ := minimum_amplitude_jets hu
    (.of_forall fun w hw => hzero.symm ▸ (mul_pos (by norm_num) (graphLower_pos h hw)).trans_le (hb w))
    (normalHessian_invertible_of_growth hu 0 fun w hw => by
      refine ⟨4*graphLower a b w,mul_pos (by norm_num) (graphLower_pos h hw),.of_forall fun q => ?_⟩
      rw [hzero,sub_zero]; grw [←hb]; rw [graphLower_smul]; ring_nf; exact le_rfl)
  have hred : (fun w => u (w,φ w)) =ᶠ[𝓝 0] fun w => K w (φ w) := he.mono fun w hw => hw _
  refine ⟨φ,R,hR,hφ,hsm,?_,?_⟩
  · filter_upwards [hm,he] with w hw he
    exact (funext he) ▸ hw.2
  · intro n v
    have ht : Tendsto (fun q : ℝ => q • v) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.smul (continuous_const (y:=v))).tendsto (0:ℝ)
    exact ((hred.comp_tendsto ht).iteratedDeriv_eq n).symm.trans ((hjets n v).trans
      (congrArg (fun L : Parameters [×n]→L[ℝ] ℝ => L (fun _ => v)) (hred.iteratedFDeriv ℝ n).eq_of_nhds))

end Petersen.HorizontalAxis
