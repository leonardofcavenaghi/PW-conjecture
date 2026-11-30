import Petersen.MixedLinearMetric
import Petersen.ActualAngularQuadratic

/-! # The raw reduced quadratic coefficient only sees reflection-odd first tensors -/

noncomputable section
namespace Petersen.GaugeComparison
open AngularChart AngularVariation FlatCoordinates Background Perturbation Filter Topology Metric Set
open scoped ContDiff Matrix
local notation "T" => Background.Total
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100

theorem longitude_radius_eq {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (hgen : (P.1 ⬝ᵥ P.2)^2<1) {G : Family} (hs : ContDiff ℝ ∞ G) (hg : slice G 0=tensor (metricField P b t))
    {r R : ℝ} (hr : 0<r) (hR : 0<R) : longitudeMinimum G r =ᶠ[𝓝 0] longitudeMinimum G R := by
  obtain ⟨u,hu,he⟩ := graph_smooth_germ hs 0 (angleInclude X) (angleInclude Y) longitudeLift₁ longitudeLift₂ (hg ▸ (angular_regular hp ht).ne_zero)
  change ∀ᶠ s in 𝓝 (0:ℝ),∀ n,u (s,n) = longitudeGraph G (s,n) at he
  have hz (n : E₄) : u (0,n) = normalGraph (metricField P b t) 0 Antipodal.longitudeX Antipodal.longitudeY n := by rw [he.self_of_nhds,longitudeGraph_apply,hg]; rfl
  have hstrict (n : E₄) (hn : n≠0) : u (0,0)<u (0,n) := by rw [hz,hz]; exact (DiagonalAxes.growth_and_global hp ht hgen).2 n hn
  have hrad : ∀ᶠ s in 𝓝 (0:ℝ),sInf ((fun n=>u (s,n)) '' closedBall 0 r)=sInf ((fun n=>u (s,n)) '' closedBall 0 R) := by
    rcases le_total r R with h | h
    · exact DiagonalAxes.nested_minima u hu.continuous hstrict hr h
    · exact (DiagonalAxes.nested_minima u hu.continuous hstrict hR h).mono fun _ e=>e.symm
  filter_upwards [hrad,he] with s h e
  unfold longitudeMinimum; simpa only [←funext e] using h

private theorem odd_bilin {n : ℕ} (L : FieldWeights n →ₗ[ℝ] FieldWeights n →ₗ[ℝ] ℝ)
    (he : ∀ W : FieldWeights n,L (W.1,0) (W.1,0)=0)
    (hi : ∀ W : FieldWeights n,L (W.1,-W.2) (W.1,-W.2)=L W W) (W : FieldWeights n) :
    L W W=L (0,W.2) (0,W.2) := by
  let E : FieldWeights n := (W.1,0)
  let O : FieldWeights n := (0,W.2)
  have h₁ : W=E+O := by ext <;> simp [E,O]
  have h₂ : (W.1,-W.2)=E-O := by ext <;> simp [E,O]
  have h := hi W
  rw [h₂,h₁] at h
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at h
  change L W W=L O O
  rw [h₁]
  simp only [map_add,LinearMap.add_apply]
  have hz : L E E=0 := he W
  linarith

def weightedField {n : ℕ} (H : Fin n → MetricField) (W : FieldWeights n) : MetricField :=
  ∑ i, (W.1 i • evenField (H i)+W.2 i • oddField (H i))

private theorem weighted_smooth {n : ℕ} {H : Fin n → MetricField} (hs : ∀ i,ContDiff ℝ ∞ (H i))
    (W : FieldWeights n) : ContDiff ℝ ∞ (weightedField H W) := by
  have ho (i) : ContDiff ℝ ∞ (oddField (H i)) := by
    apply contDiff_const.smul ((hs i).sub _)
    apply contDiff_clm_apply_iff.mpr; intro u; apply contDiff_clm_apply_iff.mpr; intro v
    exact (((hs i).comp reflectCoords.contDiff).clm_apply contDiff_const).clm_apply contDiff_const
  change ContDiff ℝ ∞ (fun x => weightedField H W x)
  simp only [weightedField,Finset.sum_apply,Pi.add_apply,Pi.smul_apply]
  apply ContDiff.sum
  intro i _
  exact ((contDiff_const (c:=W.1 i)).smul (evenField_smooth (hs i))).add ((contDiff_const (c:=W.2 i)).smul (ho i))

private theorem linear_graph_raw {P : T} {b : Vec} {t : ℝ} {n : ℕ} (H : Fin n → MetricField) (W : FieldWeights n)
    (r : ℝ) : ReflectedMinimum.quadratic (linearGraph P b t H) W r=
      iteratedDeriv 2 (longitudeMinimum (rawMetric (metricField P b t) (weightedField H W)) r) 0/2 := by
  have he (s : ℝ) : slice (rawMetric (metricField P b t) (weightedField H W)) s=
      tensor (linearMetric P b t H (s • W)) := by
    funext x u v
    simp [slice,rawMetric,weightedField,tensor,linearMetric,Finset.sum_apply,ContinuousLinearMap.sum_apply,
      Finset.mul_sum,mul_add,mul_assoc]
  unfold ReflectedMinimum.quadratic
  congr 2
  funext s
  unfold ReflectedMinimum.lowest longitudeMinimum
  congr 2
  funext n
  rw [longitudeGraph_apply,he]
  rfl

/-- One bilinear functional computes the raw curvature jet on every radius.
Dropping the even part of every first field leaves this functional unchanged. -/
theorem raw_reduction_odd {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (hgen : (P.1 ⬝ᵥ P.2)^2<1) {n : ℕ} {H : Fin n → MetricField} (hs : ∀ i,ContDiff ℝ ∞ (H i))
    (hpar : ∀ i,ParallelRestriction (fixed reflectCoords) (tensor (H i))) :
    ∃ L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ W : FieldWeights n,∀ r>0,
      iteratedDeriv 2 (longitudeMinimum (rawMetric (metricField P b t) (weightedField H W)) r) 0/2=L W.2 W.2 := by
  obtain ⟨R,hR,L,hL,he,hi⟩ := linear_reduced_bilinear hp ht hgen hs hpar
  let I := LinearMap.inr ℝ (Fin n → ℝ) (Fin n → ℝ)
  refine ⟨L.comp I |>.compl₂ I, fun W r hr => ?_⟩
  have hrR := longitude_radius_eq hp ht hgen (rawMetric_smooth (metricField_smooth P b ht) (weighted_smooth hs W))
    (rawMetric_zero _ _) hr hR
  rw [hrR.iteratedDeriv_eq 2,←linear_graph_raw,hL]
  exact odd_bilin L he hi W

end Petersen.GaugeComparison
