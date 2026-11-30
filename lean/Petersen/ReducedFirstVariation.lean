import Petersen.FlatFirstVariation
import Petersen.CorrectedFamilyReduction

/-! # The first derivative of the true minimum on all flat flags -/

noncomputable section
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily Filter Topology Metric
open scoped ContDiff

/-- The moving minimum and the undeformed choice of normal coordinate agree
at time zero. Since the latter bounds the former from above on both sides
of zero, their first derivatives coincide. -/
theorem SectionalMinimum.first_zero {t : ℝ} (ht : 0<t) {g : ℝ → TotalMetric}
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hflat : ∀ v : PlaneFrame, curvatureNumerator (Cheeger.totalMetric ht) v.p v.X v.Y=0 →
      HasDerivAt (fun q => sectional (g q) v) 0 0)
    {S : Orthogonal} {c s : ℝ} (M : SectionalMinimum ht g S c s) :
    ∀ᶠ k in 𝓝 (centralFlag c s), k∈validFlags → partialTime 1 M.value (0,k)=0 := by
  let k₀ := centralFlag c s
  have hk : Tendsto (fun k : SliceFlags => ((0:ℝ),k)) (𝓝 k₀) (𝓝 (0,k₀)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hd : ∀ᶠ z in 𝓝 ((0:ℝ),k₀), ContDiffAt ℝ 1 M.value z :=
    (M.value_smooth.of_le (by decide : (1:WithTop ℕ∞) ≤ ∞)).eventually (by decide)
  filter_upwards [hk.eventually M.realizes.eventually_nhds,hk.eventually hd,M.background_zero hbg] with k hr hs hz hv
  obtain ⟨F,hp,hb,h⟩ := hv
  let v := rotatedPlane ht (F.rotation.trans S) h 0
  have hzero : curvatureNumerator (Cheeger.totalMetric ht) v.p v.X v.Y=0 := by
    change sliceNumerator ht (Cheeger.totalMetric ht) (F.rotation.trans S) h 0=0
    have e := slice_background (g:=fun _ : ℝ => Cheeger.totalMetric ht) ht (fun _ _ _ => rfl) (F.rotation.trans S) h 0
    exact e.trans (intrinsicTimeSlice_zero ht h)
  have hval : sectional (g 0) v=0 := by
    change sliceSectional ht (g 0) (F.rotation.trans S) h 0=0
    rw [sectional_background ht hbg,timeSec_eq,intrinsicTimeSlice_zero,zero_div]
  have hq : Tendsto (fun q : ℝ => (q,k)) (𝓝 0) (𝓝 (0,k)) := (continuous_id.prodMk continuous_const).tendsto 0
  have bound : ∀ᶠ q : ℝ in 𝓝 0, M.value (q,k) ≤ sectional (g q) v := by
    filter_upwards [hq.eventually hr] with q hq'
    obtain ⟨he,hn⟩ := hq'.2 F h hp.symm hb.symm
    exact he.le.trans (hn (mem_closedBall_self M.radius_pos.le))
  have hl : IsLocalMin (fun q : ℝ => sectional (g q) v - M.value (q,k)) 0 := by
    filter_upwards [bound] with q hq'
    simpa only [hval,hz ⟨F,hp,hb,h⟩,sub_zero,sub_nonneg] using sub_nonneg.mpr hq'
  have hdiff : DifferentiableAt ℝ (fun q : ℝ => M.value (q,k)) 0 :=
    (hs.differentiableAt (by simp)).comp 0 (differentiableAt_id.prodMk (differentiableAt_const k))
  have e := hl.deriv_eq_zero
  change deriv ((fun q => sectional (g q) v) - (fun q => M.value (q,k))) 0 = 0 at e
  rw [deriv_sub (hflat v hzero).differentiableAt hdiff,(hflat v hzero).deriv,zero_sub,neg_eq_zero] at e
  simpa only [partialTime,iteratedDeriv_one] using e

end Petersen.CompactPlanes

namespace Petersen
open MetricFamily CompactPlanes BackgroundCurvature Filter Topology

/-- The corrected submersion family's actual reduced first derivative is zero
at every flat flag. It remains to arrange the signs of its second and third
derivatives. -/
theorem corrected_family_higher_jets {t : ℝ} (ht : 0<t) (a : Perturbation.Amplitudes)
    {f : Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f) :
    ∃ (g : ℝ → TotalMetric) (b : ℝ → BaseMetric) (hreg : ChartsRegular g)
      (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y),
      (∀ q, ProjectionSubmersion (g q) (b q)) ∧
      (∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y=assembled ht a f q p X Y) ∧
      ((∀ (S : Orthogonal) (c s : ℝ) (h : c^2+s^2=1),
        let m := (sectionalMinimum ht hreg hbg S h).value
        (∀ᶠ k in 𝓝 (centralFlag c s), k∈validFlags → 0≤partialTime 2 m (0,k)) ∧
        (partialTime 2 m (0,centralFlag c s)=0 → 0<partialTime 3 m (0,centralFlag c s))) →
        (∀ᶠ q in 𝓝[>] (0:ℝ), PositiveSectionalCurvature (g q)) ∧ ProposedMainTheorem) := by
  obtain ⟨g,b,hr,hbg,hp,he,H⟩ := corrected_family_reduction ht a hf
  refine ⟨g,b,hr,hbg,hp,he,fun hsign => H ?_⟩
  intro S c s h
  obtain ⟨h₂,h₃⟩ := hsign S c s h
  refine ⟨?_,h₃⟩
  have h₁ := (sectionalMinimum ht hr hbg S h).first_zero ht hbg (flat_sectional_first ht a hf hr he)
  filter_upwards [h₁,h₂] with k hk hq hv using ⟨hk hv,hq hv⟩

end Petersen
