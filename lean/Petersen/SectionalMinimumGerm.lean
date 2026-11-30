import Petersen.SectionalMinimumOverlap

/-! # Independence of reduced sectional jets from their realizing metric germ and normal ball -/

noncomputable section
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice Filter Topology Metric
open scoped ContDiff

theorem sectional_congr_inner {g k : TotalMetric} (h : ∀ p X Y, g.inner p X Y=k.inner p X Y)
    (v : PlaneFrame) : sectional g v=sectional k v := by
  have he : chartMetric g v.p=chartMetric k v.p := funext fun _ => funext fun _ => funext fun _ => h _ _ _
  simp only [sectional,curvatureNumerator,he,areaSq,h]

/-- A metric family realizing the same metric germ admits the same minimizing representative. -/
def SectionalMinimum.congr_metric {t c s : ℝ} {ht : 0<t} {S : Orthogonal} {g k : ℝ → TotalMetric}
    (M : SectionalMinimum ht g S c s) (he : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y=(k q).inner p X Y) :
    SectionalMinimum ht k S c s := by
  refine ⟨M.value,M.optimizer,M.radius,M.radius_pos,M.optimizer_at_center,M.value_smooth,M.optimizer_smooth,?_⟩
  filter_upwards [M.realizes,continuous_fst.continuousAt.tendsto.eventually he] with a ha heq
  refine ⟨ha.1,fun F h hp hb => ?_⟩
  have e : sliceSectional ht (g a.1) (F.rotation.trans S) h = sliceSectional ht (k a.1) (F.rotation.trans S) h :=
    funext (fun z => sectional_congr_inner heq _)
  exact e ▸ ha.2 F h hp hb

theorem SectionalMinimum.jet_germ {t c s : ℝ} {ht : 0<t} {S : Orthogonal}
    {g k : ℝ → TotalMetric} (M : SectionalMinimum ht g S c s) (N : SectionalMinimum ht k S c s)
    (he : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y=(k q).inner p X Y) :
    ∀ᶠ f in 𝓝 (centralFlag c s), f∈validFlags →
      (fun q => M.value (q,f)) =ᶠ[𝓝 0] fun q => N.value (q,f) := by
  have h := (M.congr_metric he).values_unique N
  obtain ⟨I,hI,J,hJ,hIJ⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [hJ] with f hf hv
  filter_upwards [hI] with q hq using hIJ ⟨hq,hf⟩ hv

/-- Two smooth normal minimizers that select the same central flag give
the same reduced value germ whenever their metric germs agree. -/
theorem SectionalMinimum.central_germ {t c s : ℝ} {ht : 0<t} (h : c^2+s^2=1) {S : Orthogonal}
    {g k : ℝ → TotalMetric} (M : SectionalMinimum ht g S c s) (N : SectionalMinimum ht k S c s)
    (he : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y=(k q).inner p X Y) :
    (fun q => M.value (q,centralFlag c s)) =ᶠ[𝓝 0] fun q => N.value (q,centralFlag c s) :=
  (M.jet_germ N he).self_of_nhds ⟨originAxes,rfl,rfl,h⟩

end Petersen.CompactPlanes
