import Petersen.SmoothDeformation
import Petersen.CompactFrameCoordinates

/-! # Joint continuity of the deformed curvature in fixed chart coordinates -/

noncomputable section
namespace Petersen.CompactPlanes
open Filter Topology Manifold GaugeComparison SphereChart RotationExpansion MetricFamily
open scoped ContDiff

abbrev SmoothInCharts (g : ℝ → TotalMetric) := ∀ (r : E₄ → Total), ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r →
  ∃ G : Family, ContDiff ℝ ∞ G ∧ ∀ q, slice G q = paramTensor (g q) r

/-- Local coordinate representatives of a normalized frame give a
continuous germ for the curvature of the deformed family at that frame. -/
theorem numerator_continuous_of_chart {t : ℝ} (ht : 0<t) {g : ℝ → TotalMetric} (hg : SmoothInCharts g)
    (q₀ : ℝ) (v₀ : Frame) {r : E₄ → Total} (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r)
    (x a b : Frame → E₄) (hx : ContinuousAt x v₀) (ha : ContinuousAt a v₀) (hb : ContinuousAt b v₀)
    (hv : ∀ᶠ v in 𝓝 v₀, r (x v)=base v ∧ (mfderiv 𝓘(ℝ,E₄) totalModel r (x v)).IsInvertible ∧
      mfderiv 𝓘(ℝ,E₄) totalModel r (x v) (a v)=first ht v ∧
      mfderiv 𝓘(ℝ,E₄) totalModel r (x v) (b v)=second ht v) :
    ContinuousAt (fun z : ℝ × Frame => numerator ht (g z.1) z.2) (q₀,v₀) := by
  obtain ⟨G,hG,he⟩ := hg r hr
  let p := (q₀,x v₀,a v₀,b v₀)
  let M := spatialField G q₀
  let D := mfderiv 𝓘(ℝ,E₄) totalModel r (x v₀)
  have field (v w : E₄) : M (x v₀) v w = (g q₀).inner (r (x v₀)) (D v) (D w) :=
    congrArg (fun T : ChartTensor => T (x v₀) v w) (he q₀)
  obtain ⟨L,hL⟩ := hv.self_of_nhds.2.1
  have hpos (v : E₄) (hn : v ≠ 0) : 0 < M (x v₀) v v := by
    rw [field]
    apply (g q₀).pos
    change (mfderiv 𝓘(ℝ,E₄) totalModel r (x v₀)) v ≠ 0
    rw [←hL]
    exact L.map_ne_zero_iff.mpr hn
  have hreg := field_matrix_regular M (x v₀) (fun v w => by rw [field,field,(g q₀).symm]) hpos
  let K (u : ℝ × E₄ × E₄ × E₄) := coordinateCurvature (slice G u.1) u.2.1 u.2.2.1 u.2.2.2
  have hc : ContinuousAt K p :=
    (curvature_joint hG contDiff_fst contDiff_snd.fst contDiff_snd.snd.fst contDiff_snd.snd.snd p hreg.ne_zero).continuousAt
  let c (z : ℝ × Frame) := (z.1,x z.2,a z.2,b z.2)
  have hm : ContinuousAt c (q₀,v₀) := continuousAt_fst.prodMk
    ((hx.comp continuousAt_snd).prodMk ((ha.comp continuousAt_snd).prodMk (hb.comp continuousAt_snd)))
  have hK : ContinuousAt K (c (q₀,v₀)) := hc
  apply (hK.comp (f := c) (x := (q₀,v₀)) hm).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually hv] with z hz
  change numerator ht (g z.1) z.2 = coordinateCurvature (slice G z.1) _ _ _
  rw [he,intrinsic_in_param _ hr _ hz.2.1,hz.2.2.1,hz.2.2.2,hz.1]
  rfl

/-- Uniform positivity on the whole plane bundle follows from joint
positivity near each flat frame, once the family is continuous on the other
frames. No globally chosen graph minimizer is required. -/
theorem eventually_positive_of_flat_germs {t : ℝ} (ht : 0<t) (g : ℝ → TotalMetric)
    (h₀ : ∀ v, numerator ht (g 0) v = numerator ht (Cheeger.totalMetric ht) v)
    (hc : ∀ f ∉ zeroSet, ContinuousAt (fun z : ℝ × Frame => numerator ht (g z.1) z.2) (0,f))
    (hflat : ∀ f ∈ zeroSet, ∀ᶠ z in 𝓝 ((0:ℝ),f), 0 < z.1 → 0 < numerator ht (g z.1) z.2) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), PositiveSectionalCurvature (g q) := by
  have hall : ∀ᶠ q in 𝓝 (0:ℝ), ∀ f ∈ (Set.univ : Set Frame), 0<q → 0<numerator ht (g q) f := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro f _
    by_cases h : f ∈ zeroSet
    · exact hflat f h
    · have hp : 0 < numerator ht (g 0) f := by
        rw [h₀]
        exact lt_of_le_of_ne (BackgroundTime.intrinsic_nonneg ht _ _ _) (Ne.symm (fun hz => h ((background_zero_iff ht f).mp hz)))
      have hn : ∀ᶠ z in 𝓝 ((0:ℝ),f), 0 < numerator ht (g z.1) z.2 := (hc f h) (lt_mem_nhds hp)
      exact hn.mono fun _ hq _ => hq
  filter_upwards [hall.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with q hq hpos
  exact (positive_iff ht _).mpr fun f => hq f (Set.mem_univ _) hpos

/-- The actual curvature of any smooth metric family on the compact domain
is jointly continuous, including through the exceptional angular planes. -/
theorem numerator_joint {t : ℝ} (ht : 0<t) {g : ℝ → TotalMetric} (hg : SmoothInCharts g) :
    Continuous (fun z : ℝ × Frame => numerator ht (g z.1) z.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨q,v⟩
  obtain ⟨x,a,b,_,hx,ha,hb,he⟩ := local_coordinates ht v
  exact numerator_continuous_of_chart ht hg q v (inverseChart_smooth (base v)) x a b hx ha hb he

theorem numerator_congr {t : ℝ} (ht : 0<t) {g k : TotalMetric}
    (h : ∀ p X Y, g.inner p X Y = k.inner p X Y) (v : Frame) : numerator ht g v = numerator ht k v := by
  change coordinateCurvature (chartMetric g _) _ _ _ = coordinateCurvature (chartMetric k _) _ _ _
  have eqn (p : Total) : chartMetric g p = chartMetric k p := funext fun _ => funext fun _ => funext fun _ => h _ _ _
  rw [eqn]

/-- For the manuscript's metric, positivity on the compact complement of
any neighborhood of the background zero set holds uniformly for small
parameters, with no curvature regularity hypothesis left to discharge. -/
theorem deformed_complement {t : ℝ} (ht : 0<t) (a : Perturbation.Amplitudes)
    {f : Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f) :
    ∃ (g : ℝ → TotalMetric) (b : ℝ → BaseMetric), (∀ q, ProjectionSubmersion (g q) (b q)) ∧
      (∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y = assembled ht a f q p X Y) ∧
      (∀ U : Set Frame, IsOpen U → zeroSet ⊆ U →
        ∃ ε > (0:ℝ), ∀ᶠ q in 𝓝 0, ∀ v ∉ U, ε ≤ numerator ht (g q) v) ∧
      ((∀ v ∈ zeroSet, ∀ᶠ z in 𝓝 ((0:ℝ),v), 0 < z.1 → 0 < numerator ht (g z.1) z.2) →
        ∀ᶠ q in 𝓝[>] (0:ℝ), PositiveSectionalCurvature (g q)) := by
  obtain ⟨g,b,hproj,hg,h₀,hreg⟩ := smooth_deformation ht a hf
  have hc := numerator_joint ht hreg
  exact ⟨g,b,hproj,hg,fun _ ho hz => positive_persists ht ho hz _ (fun v _ => numerator_congr ht h₀ v)
    (fun _ _ => hc.continuousAt),eventually_positive_of_flat_germs ht g (numerator_congr ht h₀) (fun _ _ => hc.continuousAt)⟩

end Petersen.CompactPlanes
