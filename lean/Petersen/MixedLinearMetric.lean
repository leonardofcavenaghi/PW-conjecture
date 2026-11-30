import Petersen.DiagonalAxisGrowth
import Petersen.AmplitudeDeformation
import Petersen.ReflectedMinimum
import Petersen.AngularGaugeReduction

/-! # Polarization of linear metric perturbations in the genuine angular graph -/

noncomputable section
open Filter Topology Metric Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart FlatCoordinates Background Antipodal MetricFamily
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100
set_option maxHeartbeats 700000
local notation "T" => Background.Total
local notation "V₃" => Background.Vec
variable {n : ℕ}
abbrev FieldWeights (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- Independently weight the even and odd pieces of a finite family of
first metric tensors. This includes the original family on the diagonal. -/
def linearMetric (P : T) (b : V₃) (t : ℝ) (H : Fin n → MetricField) (a : FieldWeights n) : MetricField :=
  metricField P b t + ∑ i, ((a.1 i) • evenField (H i) + (a.2 i) • oddField (H i))

private theorem odd_smooth {G : MetricField} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (oddField G) := by
  apply contDiff_const.smul (hG.sub _)
  apply contDiff_clm_apply_iff.mpr; intro u; apply contDiff_clm_apply_iff.mpr; intro v
  exact ((hG.comp reflectCoords.contDiff).clm_apply contDiff_const).clm_apply contDiff_const

private theorem linearMetric_joint (P : T) (b : V₃) {t : ℝ} (ht : 0<t) {H : Fin n → MetricField}
    (hs : ∀ i, ContDiff ℝ ∞ (H i)) : ContDiff ℝ ∞ (fun z : FieldWeights n × E₄ => linearMetric P b t H z.1 z.2) := by
  have he (a : FieldWeights n) (x : E₄) : linearMetric P b t H a x = metricField P b t x +
      ∑ i, (a.1 i • evenField (H i) x + a.2 i • oddField (H i) x) := by simp [linearMetric,Finset.sum_apply]
  simp only [he]; apply ((metricField_smooth P b ht).comp contDiff_snd).add
  apply ContDiff.sum; intro i _
  have ha : ContDiff ℝ ∞ (fun z : FieldWeights n × E₄ => z.1.1 i) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun z : FieldWeights n × E₄ => z.1.2 i) := by fun_prop
  exact (ha.smul ((evenField_smooth (hs i)).comp contDiff_snd)).add (hb.smul ((odd_smooth (hs i)).comp contDiff_snd))

private theorem linearMetric_smooth (P : T) (b : V₃) {t : ℝ} (ht : 0<t) {H : Fin n → MetricField}
    (hs : ∀ i, ContDiff ℝ ∞ (H i)) (W : FieldWeights n) : ContDiff ℝ ∞ (linearMetric P b t H W) := by
  change ContDiff ℝ ∞ (fun x => linearMetric P b t H W x)
  simp only [linearMetric,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  apply (metricField_smooth P b ht).add
  apply ContDiff.sum; intro i _
  exact ((contDiff_const (c:=W.1 i)).smul (evenField_smooth (hs i))).add ((contDiff_const (c:=W.2 i)).smul (odd_smooth (hs i)))

private theorem odd_reflected (H : MetricField) (x u v : E₄) :
    oddField H (reflectCoords x) (reflectCoords u) (reflectCoords v) = -oddField H x u v := by
  change (1/2:ℝ)*(H (reflectCoords x) (reflectCoords u) (reflectCoords v) -
      H (reflectCoords (reflectCoords x)) (reflectCoords (reflectCoords u)) (reflectCoords (reflectCoords v))) =
    -((1/2:ℝ)*(H x u v-H (reflectCoords x) (reflectCoords u) (reflectCoords v)))
  simp only [reflectCoords_apply,neg_neg]; ring

private theorem linearMetric_apply (P : T) (b : V₃) (t : ℝ) (H : Fin n → MetricField) (a : FieldWeights n) (x u v : E₄) :
    linearMetric P b t H a x u v = metricField P b t x u v +
      ∑ i, (a.1 i*evenField (H i) x u v + a.2 i*oddField (H i) x u v) := by
  simp [linearMetric,Finset.sum_apply,ContinuousLinearMap.sum_apply]

theorem linearMetric_reflected {P : T} {b : V₃} (hq : Equatorial P b) {t : ℝ} (ht : 0<t)
    (H : Fin n → MetricField) (a : FieldWeights n) (x u v : E₄) :
    linearMetric P b t H a (reflectCoords x) (reflectCoords u) (reflectCoords v) = linearMetric P b t H (a.1,-a.2) x u v := by
  simp [linearMetric_apply,reflection_metric hq ht,evenField_invariant,odd_reflected]

theorem linearMetric_even_parallel {P : T} {b : V₃} (hq : Equatorial P b) {t : ℝ} (ht : 0<t)
    {H : Fin n → MetricField} (hp : ∀ i, ParallelRestriction (fixed reflectCoords) (tensor (H i))) (a : Fin n → ℝ) :
    ParallelRestriction (fixed reflectCoords) (tensor (linearMetric P b t H (a,0))) := by
  intro U hU W hW x hx
  have hbase := parallel_metric hq ht U hU W hW x hx
  change metricField P b t x U W=metricField P b t 0 U W at hbase
  have he (i) : evenField (H i) x U W = evenField (H i) 0 U W := by
    change (1/2:ℝ)*(H i x U W + H i (reflectCoords x) (reflectCoords U) (reflectCoords W)) =
      (1/2:ℝ)*(H i 0 U W+H i (reflectCoords 0) (reflectCoords U) (reflectCoords W))
    have hh := hp i U hU W hW x hx; change H i x U W = H i 0 U W at hh
    rw [map_zero,mem_fixed.mp hx,mem_fixed.mp hU,mem_fixed.mp hW,hh]
  simp [tensor,linearMetric_apply,hbase,he]

def linearGraph (P : T) (b : V₃) (t : ℝ) (H : Fin n → MetricField) (W : FieldWeights n) (s : ℝ) :=
  normalGraph (linearMetric P b t H (s • W)) 0 longitudeX longitudeY

private theorem linearGraph_extension {P : T} {b : V₃} (hq : Equatorial P b) {t : ℝ} (ht : 0<t)
    {H : Fin n → MetricField} (hs : ∀ i, ContDiff ℝ ∞ (H i)) :
    ∃ u : FieldWeights n × E₄ → ℝ, ContDiff ℝ ∞ u ∧ ∀ W, ∀ᶠ s in 𝓝 (0:ℝ), ∀ v,u (s • W,v) = linearGraph P b t H W s v := by
  let F (z : FieldWeights n × E₄) := linearMetric P b t H z.1 z.2
  have hF : ContDiff ℝ ∞ F := linearMetric_joint P b ht hs
  have hM : Continuous (fun a => (metricMatrix (parameterSlice F a) 0).det) := by
    apply Continuous.matrix_det; apply continuous_matrix; intro i j
    exact ((((hF.comp (contDiff_id.prodMk (contDiff_const (c:=(0:E₄))))).clm_apply (contDiff_const (c:=coordBasis i))).clm_apply (contDiff_const (c:=coordBasis j))).continuous)
  have he : parameterSlice F 0 = tensor (metricField P b t) := by funext x u v; change linearMetric _ _ _ _ 0 _ _ _ = _; simp [linearMetric_apply,tensor]
  have hdet : (metricMatrix (parameterSlice F 0) 0).det ≠ 0 := he ▸ (angular_regular hq ht).ne_zero
  obtain ⟨σ,hσ,hid,hpos⟩ := bounded_parameters (U:={a | (metricMatrix (parameterSlice F a) 0).det≠0}) (hM.continuousAt.eventually_ne hdet)
  let u (z : FieldWeights n × E₄) := coordinateCurvature (parameterSlice F (σ z.1)) 0 (longitudeX,z.2.1) (longitudeY,z.2.2)
  refine ⟨u,contDiff_iff_contDiffAt.mpr (fun z=> curvature_parameters hF (hσ.comp contDiff_fst) contDiff_const
      (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd)) (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)) z (hpos _)),?_⟩
  intro W; have htend : Tendsto (fun s : ℝ => s • W) (𝓝 0) (𝓝 0) := by simpa using (continuous_id.smul (continuous_const (y:=W))).tendsto (0:ℝ)
  filter_upwards [htend.eventually hid] with s h v
  change coordinateCurvature (parameterSlice F (σ (s • W))) _ _ _ = _; rw [show σ (s • W)=s • W from h]; rfl

/-- All linear first-jet tests at a generic flag share a single reduced
bilinear functional. Its even-even part vanishes and reflection fixes its
quadratic form. Both conclusions concern the actual graph minima. -/
theorem linear_reduced_bilinear {P : T} {b : V₃} (hq : Equatorial P b) {t : ℝ} (ht : 0<t)
    (hgen : (P.1 ⬝ᵥ P.2)^2<1) {H : Fin n → MetricField} (hs : ∀ i, ContDiff ℝ ∞ (H i))
    (hp : ∀ i, ParallelRestriction (fixed reflectCoords) (tensor (H i))) :
    ∃ r : ℝ,0<r ∧ ∃ L : FieldWeights n →ₗ[ℝ] FieldWeights n →ₗ[ℝ] ℝ,
      (∀ W,ReflectedMinimum.quadratic (linearGraph P b t H) W r = L W W) ∧
      (∀ W : FieldWeights n, L (W.1,0) (W.1,0) = 0) ∧ ∀ W : FieldWeights n,L (W.1,-W.2) (W.1,-W.2)=L W W := by
  let K := linearGraph P b t H
  have hg := DiagonalAxes.background_growth hq ht hgen
  have hzero (v : E₄) : K 0 0 v=normalGraph (metricField P b t) 0 longitudeX longitudeY v := by simp [K,linearGraph,linearMetric]
  have hsm := linearMetric_smooth P b ht hs
  let flip (W : FieldWeights n) := (W.1,-W.2)
  have href (W : FieldWeights n) (s : ℝ) (v : E₄) : K W s (-v) = K (flip W) s v := by
    let G := linearMetric P b t H (s • W)
    have he : ChartCurvature.pull reflectionEquiv G = tensor (linearMetric P b t H (s • flip W)) := by
      funext x u v
      simp only [ChartCurvature.pull,reflectionEquiv.fderiv]
      change linearMetric P b t H (s • W) (reflectCoords x) (reflectCoords u) (reflectCoords v) = linearMetric P b t H (s • (W.1,-W.2)) x u v
      rw [linearMetric_reflected hq ht]
      simp only [Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_neg]
    have h := LinearCoordinates.curvature_pull reflectionEquiv (G:=G) 0 ((hsm (s • W)).differentiable (by simp) _) (longitudeX,v.1) (longitudeY,v.2)
    rw [he,map_zero] at h; exact h.symm
  apply ReflectedMinimum.bilinear_of_rays (linearGraph_extension hq ht hs) (by simpa only [←hzero] using hg.strict) (fun v hv => by simpa only [←hzero] using hg.quadratic v hv)
    (fun W => (W.1,0)) flip _ (fun W => .of_forall (href W))
  intro W; apply Filter.Eventually.of_forall; intro s
  have heq : flip (W.1,0) = (W.1,0) := by simp [flip]
  refine ⟨?_,fun v => by simpa only [heq] using href (W.1,0) s v⟩
  let G := linearMetric P b t H (s • (W.1,0))
  have hi (x a b' : E₄) : G (reflectCoords x) (reflectCoords a) (reflectCoords b')=G x a b' := by
    simpa only [G,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,smul_zero,neg_zero] using linearMetric_reflected hq ht H (s • ((W.1,0):FieldWeights n)) x a b'
  apply curvature_zero (G:=G) (fun U V => ((hsm _).clm_apply contDiff_const).clm_apply contDiff_const) (fun z=>by simp [reflectCoords_apply]) hi
    (by simpa only [G,Prod.smul_mk,smul_zero] using linearMetric_even_parallel hq ht hp (s • W.1))
    (fixed_iff _ |>.2 rfl) (fixed_iff _ |>.2 rfl) (fixed_iff _ |>.2 rfl)

end Petersen.GaugeComparison
