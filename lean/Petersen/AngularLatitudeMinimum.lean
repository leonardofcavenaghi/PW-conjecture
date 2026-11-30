import Petersen.AngularLatitudeJets

/-! # Angular graph infima versus the intrinsic moving sectional minimum -/

noncomputable section
open Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.FixedLatitude
open Background BackgroundCurvature Background.LatitudeSlice CompactPlanes DiagonalAxes AngularChart Antipodal GaugeComparison
local notation "Frame" => Background.LatitudeSlice.Axes
local notation "P₀" => Certificate.CheegerCurvature.center

/-- A fixed-radius angular graph infimum on any generic phase has the
second derivative of the intrinsic moving sectional minimum times the
background angular frame area. At a zero, locally minimal quadratic,
the same statement holds for the third derivative. -/
theorem angular_minimum_jets_critical {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (hb : b≠0) (F : Frame)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g) (M : SectionalMinimum ht g F.rotation a b)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hflat : ∀ v : PlaneFrame, curvatureNumerator (Cheeger.totalMetric ht) v.p v.X v.Y=0 →
      HasDerivAt (fun q => sectional (g q) v) 0 0)
    {G : Family} (hG : ContDiff ℝ ∞ G)
    (hchart : ∀ᶠ s in 𝓝 0, slice G s=paramTensor (g s) (sphereParam (rotated_equatorial F (center_equatorial h))))
    {r : ℝ} (hr : 0<r) :
    let Q := partialTime 2 M.value (0,centralFlag a b)
    iteratedDeriv 2 (longitudeMinimum G r) 0=1/(1+2*t)*Q ∧
      (Q=0 → CriticalOnFlags (fun f => partialTime 2 M.value (0,f)) (centralFlag a b) →
        iteratedDeriv 3 (longitudeMinimum G r) 0=1/(1+2*t)*partialTime 3 M.value (0,centralFlag a b)) := by
  let P := move F.linear (P₀ a b)
  let B := F.linear Perturbation.ez
  let hp := rotated_equatorial F (center_equatorial h)
  have hG₀ : slice G 0=FlatCoordinates.tensor (metricField P B t) := by
    rw [hchart.self_of_nhds]
    funext x X Y
    exact (hbg _ _ _).trans (actual_metric hp ht x X Y).symm
  have hgen : (P.1 ⬝ᵥ P.2)^2<1 := by
    change (F.linear (P₀ a b).1 ⬝ᵥ F.linear (P₀ a b).2)^2<1
    rw [F.preserves_dot,show (P₀ a b).1 ⬝ᵥ (P₀ a b).2=a by simp [Certificate.CheegerCurvature.center]]
    linarith [sq_pos_of_ne_zero hb]
  obtain ⟨_,φ,hφ,hφ₀,hs,hmin⟩ := longitude_stationary hp ht hgen hG hG₀ hr
  let A := fixedArea g F.rotation h
  let u := fixedSec g F.rotation h
  have hAu : ContDiff ℝ ∞ (A*u) := (fixed_smooth hg F.rotation h).1.mul (fixed_smooth hg F.rotation h).2
  let J : ℝ × E₄ → ℝ × Normal := fun p => (p.1,angularTilt.symm p.2)
  let L := (A*u) ∘ J
  have hL : ContDiff ℝ ∞ L := hAu.comp (contDiff_fst.prodMk (angularTilt.symm.toContinuousLinearMap.contDiff.comp contDiff_snd))
  have hnum : ∀ᶠ s in 𝓝 0, ∀ n, longitudeGraph G (s,n)=L (s,n) := by
    filter_upwards [hchart] with s he n
    rw [longitudeGraph_apply,he]
    have hn := angleNum_tilt h F g s (angularTilt.symm n)
    rw [angularTilt.apply_symm_apply] at hn
    exact hn
  have hlg : longitudeGraph G =ᶠ[𝓝 (0,0)] L :=
    (continuous_fst.continuousAt.tendsto.eventually hnum).mono (fun p hp => hp p.2)
  let ψ := angularTilt.symm ∘ φ
  have hψ : ContDiffAt ℝ ∞ ψ 0 := angularTilt.symm.toContinuousLinearMap.contDiff.contDiffAt.comp 0 hφ
  have hψ₀ : ψ 0=0 := by simp [ψ,hφ₀]
  have htφ : Tendsto (fun q : ℝ => (q,φ q)) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [id_eq,hφ₀] using (continuousAt_id.prodMk hφ.continuousAt).tendsto
  have hstat : ∀ᶠ s in 𝓝 0, normalDifferential (A*u) (s,ψ s)=0 := by
    filter_upwards [htφ.eventually (normalDifferential_germ hlg),hs] with s he hs
    have he' : normalDifferential L (s,φ s)=0 := he.symm.trans hs
    have hslice : ContDiff ℝ ∞ (fun v => L (s,v)) := hL.comp (contDiff_const.prodMk contDiff_id)
    have hd := ((hslice.differentiable (by simp) (angularTilt (ψ s))).hasFDerivAt.comp (ψ s) angularTilt.toContinuousLinearMap.hasFDerivAt).fderiv
    have eqn : (fun v => L (s,v)) ∘ angularTilt=fun v => (A*u) (s,v) := by funext v; simp [L,J]
    rw [eqn,show angularTilt (ψ s)=φ s from angularTilt.apply_symm_apply _,←normalDifferential_eq hL,he',ContinuousLinearMap.zero_comp] at hd
    exact (normalDifferential_eq hAu s (ψ s)).trans hd
  have hj := angular_stationary_jets_critical ht h hb F hg M hbg hflat (hψ.of_le (by decide)) hψ₀ hstat
  have he : longitudeMinimum G r =ᶠ[𝓝 0] fun s => angleNum hp g (s,angularTilt (ψ s)) := by
    filter_upwards [hmin,hchart] with s hm hc
    rw [hm,longitudeGraph_apply,hc,show angularTilt (ψ s)=φ s from angularTilt.apply_symm_apply _]
    rfl
  dsimp only
  exact ⟨(he.iteratedDeriv_eq 2).trans hj.1,fun hz hm => (he.iteratedDeriv_eq 3).trans (hj.2 hz hm)⟩

theorem angular_minimum_jets {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (hb : b≠0) (F : Frame)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g) (M : SectionalMinimum ht g F.rotation a b)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hflat : ∀ v : PlaneFrame, curvatureNumerator (Cheeger.totalMetric ht) v.p v.X v.Y=0 →
      HasDerivAt (fun q => sectional (g q) v) 0 0)
    {G : Family} (hG : ContDiff ℝ ∞ G)
    (hchart : ∀ᶠ s in 𝓝 0, slice G s=paramTensor (g s) (sphereParam (rotated_equatorial F (center_equatorial h))))
    {r : ℝ} (hr : 0<r) :
    let Q := partialTime 2 M.value (0,centralFlag a b)
    iteratedDeriv 2 (longitudeMinimum G r) 0=1/(1+2*t)*Q ∧
      (Q=0 → (∀ᶠ f in 𝓝 (centralFlag a b), f∈validFlags → 0≤partialTime 2 M.value (0,f)) →
        iteratedDeriv 3 (longitudeMinimum G r) 0=1/(1+2*t)*partialTime 3 M.value (0,centralFlag a b)) := by
  have hj := angular_minimum_jets_critical ht h hb F hg M hbg hflat hG hchart hr
  exact ⟨hj.1,fun hz hm => hj.2 hz (criticalOnFlags_of_min (hm.mono (fun _ h h' => hz.le.trans (h h'))))⟩

/-- Specialization to the manuscript's corrected Schur metric. The first
variation vanishes on every flat flag by the geometry of this deformation. -/
theorem corrected_angular_minimum_jets {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (hb : b≠0) (F : Frame)
    (A : Perturbation.Amplitudes) {f : Petersen.Total → Perturbation.CorrectionValues} (hf : MetricFamily.SmoothCorrections f)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g) (M : SectionalMinimum ht g F.rotation a b)
    (he : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y=MetricFamily.assembled ht A f q p X Y)
    {G : Family} (hG : ContDiff ℝ ∞ G)
    (hchart : ∀ᶠ s in 𝓝 0, slice G s=paramTensor (g s) (sphereParam (rotated_equatorial F (center_equatorial h))))
    {r : ℝ} (hr : 0<r) :
    let Q := partialTime 2 M.value (0,centralFlag a b)
    iteratedDeriv 2 (longitudeMinimum G r) 0=1/(1+2*t)*Q ∧
      (Q=0 → (∀ᶠ f in 𝓝 (centralFlag a b), f∈validFlags → 0≤partialTime 2 M.value (0,f)) →
        iteratedDeriv 3 (longitudeMinimum G r) 0=1/(1+2*t)*partialTime 3 M.value (0,centralFlag a b)) :=
  angular_minimum_jets ht h hb F hg M
    (fun p X Y => (he.self_of_nhds p X Y).trans (MetricFamily.assembled_zero ht A f p X Y))
    (MetricFamily.flat_sectional_first ht A hf hg he) hG hchart hr

theorem corrected_angular_minimum_jets_critical {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (hb : b≠0) (F : Frame)
    (A : Perturbation.Amplitudes) {f : Petersen.Total → Perturbation.CorrectionValues} (hf : MetricFamily.SmoothCorrections f)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g) (M : SectionalMinimum ht g F.rotation a b)
    (he : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y=MetricFamily.assembled ht A f q p X Y)
    {G : Family} (hG : ContDiff ℝ ∞ G)
    (hchart : ∀ᶠ s in 𝓝 0, slice G s=paramTensor (g s) (sphereParam (rotated_equatorial F (center_equatorial h))))
    {r : ℝ} (hr : 0<r) :
    let Q := partialTime 2 M.value (0,centralFlag a b)
    iteratedDeriv 2 (longitudeMinimum G r) 0=1/(1+2*t)*Q ∧
      (Q=0 → CriticalOnFlags (fun f => partialTime 2 M.value (0,f)) (centralFlag a b) →
        iteratedDeriv 3 (longitudeMinimum G r) 0=1/(1+2*t)*partialTime 3 M.value (0,centralFlag a b)) :=
  angular_minimum_jets_critical ht h hb F hg M
    (fun p X Y => (he.self_of_nhds p X Y).trans (MetricFamily.assembled_zero ht A f p X Y))
    (MetricFamily.flat_sectional_first ht A hf hg he) hG hchart hr

end Petersen.FixedLatitude
