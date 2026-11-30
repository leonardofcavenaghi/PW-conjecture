import Petersen.AssembledFirstVariation
import Petersen.AngularGaugeReduction
import Petersen.LatitudeSectionalMinimum

/-! # The true first curvature variation on every Cheeger zero plane -/

noncomputable section
namespace Petersen.MetricFamily
open Manifold Filter Topology FlatCoordinates AngularChart GaugeComparison Background
open CompactPlanes Background.LatitudeSlice
open scoped ContDiff Matrix

/-- In an angular chart, the derivative of the actual assembled family
has constant tangential entries on the full flat torus. -/
theorem angular_timeD_parallel {t : ℝ} (ht : 0<t) (a : Perturbation.Amplitudes)
    {f : Petersen.Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f)
    {g : ℝ → TotalMetric}
    (he : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y = assembled ht a f q p X Y)
    {P : Background.Total} {b : Vec} (hb : Equatorial P b) {G : Family}
    (hg : ContDiff ℝ ∞ G) (hG : ∀ q, slice G q = paramTensor (g q) (sphereParam hb)) :
    ParallelRestriction (fixed reflectCoords) (slice (timeD G) 0) := by
  have entry (z U V : E₂) : slice (timeD G) 0 (z,0) (U,0) (V,0) =
      Perturbation.firstAngular t a b (U 0) (U 1) (V 0) (V 1) := by
    let r := sphereParam hb
    let p := r (z,0)
    let D := mfderiv 𝓘(ℝ,E₄) totalModel r (z,0)
    have hq : (fun q => slice G q (z,0) (U,0) (V,0)) =ᶠ[𝓝 0]
        fun q => assembled ht a f q p (D (U,0)) (D (V,0)) := by
      filter_upwards [he] with q h
      rw [hG]; exact h _ _ _
    have htime := (Expression.entry (U,0) (V,0)).parameter_deriv hg 0 (z,0)
    change HasDerivAt (fun q => slice G q (z,0) (U,0) (V,0)) (slice (timeD G) 0 (z,0) (U,0) (V,0)) 0 at htime
    rw [←htime.deriv,hq.deriv_eq,assembled_first ht a f hf]
    change Perturbation.first (Cheeger.ambientPoint (sphereParam hb (z,0))) ht a
      (Cheeger.ambientD _ (mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hb) (z,0) (U,0)))
      (Cheeger.ambientD _ (mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hb) (z,0) (V,0))) = _
    rw [sphereParam_differential,sphereParam_differential,sphereParam_ambient,angular_differential hb,angular_differential hb]
    exact Perturbation.first_on_torus (equatorial_param hb z) ht a _ _ _ _
  rintro ⟨U,u⟩ hU ⟨V,v⟩ hV ⟨z,w⟩ hz
  obtain rfl : u=0 := (fixed_iff _).mp hU
  obtain rfl : v=0 := (fixed_iff _).mp hV
  obtain rfl : w=0 := (fixed_iff _).mp hz
  exact (entry z U V).trans (entry 0 U V).symm

/-- At every flat two-plane of every positive-time Cheeger metric the
first derivative of the intrinsic curvature numerator vanishes, for all
four amplitudes and every smooth choice of correction functions. -/
theorem flat_numerator_first {t : ℝ} (ht : 0<t) (a : Perturbation.Amplitudes)
    {f : Petersen.Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g)
    (he : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y = assembled ht a f q p X Y)
    (v : PlaneFrame) (hzero : curvatureNumerator (Cheeger.totalMetric ht) v.p v.X v.Y=0) :
    HasDerivAt (fun q => curvatureNumerator (g q) v.p v.X v.Y) 0 0 := by
  obtain ⟨b,hb,hspan⟩ := (BackgroundTime.intrinsic_zero_iff_angular ht v.p v.X v.Y v.independent).mp hzero
  let P := Cheeger.ambientPoint v.p
  let r := sphereParam hb
  let D := mfderiv 𝓘(ℝ,E₄) totalModel r 0
  have hp : r 0=v.p := ambientPoint_injective (by rw [sphereParam_ambient]; simp [param,circle,sphereVector])
  have lift (Z : E₄) (hZ : Cheeger.ambientD v.p Z ∈ angularPlane P b) :
      ∃ u : E₄, u ∈ fixed reflectCoords ∧ D u=Z := by
    obtain ⟨e,k,hek⟩ := mem_angularPlane.mp hZ
    refine ⟨angleInclude (e,k),angleInclude_mem _,Cheeger.ambientD_injective v.p ?_⟩
    calc Cheeger.ambientD v.p (D (angleInclude (e,k))) = Cheeger.ambientD (r 0) (D (angleInclude (e,k))) := by rw [hp]
      _ = fderiv ℝ (param P b) (0,0) (angleVector (e,k),0) := sphereParam_differential hb _ _
      _ = angular P b e k := by rw [angular_differential hb]; simp [P,param,circle,sphereVector]
      _ = Cheeger.ambientD v.p Z := hek
  obtain ⟨X,hX,hDX⟩ := lift v.X (hspan ▸ Submodule.subset_span (Set.mem_insert _ _))
  obtain ⟨Y,hY,hDY⟩ := lift v.Y (hspan ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  obtain ⟨G,hG,hrep⟩ := hg r (sphereParam_smooth hb)
  have hrep' (q : ℝ) : slice G q = paramTensor (g q) r := hrep q
  have hbg : slice G 0 = tensor (metricField P b t) := by
    rw [hrep']; funext x U V
    exact ((he.self_of_nhds _ _ _).trans (assembled_zero ht a f _ _ _)).trans (actual_metric hb ht x U V).symm
  have h := curvature_deriv_of_parallel hG ((fixed reflectCoords).zero_mem) hX hY
    (by rw [hbg]; exact (angular_regular hb ht).ne_zero)
    (fun U hU V hV W => by rw [hbg]; exact parallel_frame hb ht (fixed reflectCoords).zero_mem hU hV W)
    (angular_timeD_parallel ht a hf he hb hG hrep')
  have eqn (q : ℝ) : coordinateCurvature (slice G q) 0 X Y = curvatureNumerator (g q) v.p v.X v.Y := by
    rw [hrep']
    refine (intrinsic_in_param (g q) (r:=r) (sphereParam_smooth hb) 0 (sphereParam_regular hb 0) X Y).trans ?_
    change curvatureNumerator _ (r 0) (D X) (D Y)=_
    rw [hDX,hDY,hp]
  simpa only [eqn] using h

/-- Normalizing by the metric area preserves the vanishing first derivative
at a background flat plane. -/
theorem flat_sectional_first {t : ℝ} (ht : 0<t) (a : Perturbation.Amplitudes)
    {f : Petersen.Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g)
    (he : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y = assembled ht a f q p X Y)
    (v : PlaneFrame) (hzero : curvatureNumerator (Cheeger.totalMetric ht) v.p v.X v.Y=0) :
    HasDerivAt (fun q => sectional (g q) v) 0 0 := by
  obtain ⟨_,B,U,_,hB,hU,hpair⟩ := ambient_germs hg v.p
  have hs (X Y : E₄) : ContDiff ℝ ∞ (fun q => (g q).inner v.p X Y) := by
    have e (q : ℝ) := (hpair v.p (mem_of_mem_nhds hU) q X Y).2
    rw [←funext e]
    exact hB.comp (contDiff_id.prodMk contDiff_const)
  have harea : DifferentiableAt ℝ (fun q => areaSq (g q) v) 0 :=
    ((((hs v.X v.X).mul (hs v.Y v.Y)).sub ((hs v.X v.Y).pow 2)).differentiable (by simp)) 0
  have hbg (p X Y) := (he.self_of_nhds p X Y).trans (assembled_zero ht a f p X Y)
  have hc : chartMetric (g 0) v.p = chartMetric (Cheeger.totalMetric ht) v.p :=
    funext fun _ => funext fun _ => funext fun _ => hbg _ _ _
  have hz : curvatureNumerator (g 0) v.p v.X v.Y=0 := by
    simpa only [curvatureNumerator,hc] using hzero
  simpa only [hz,zero_mul,sub_zero,zero_div] using
    (flat_numerator_first ht a hf hg he v hzero).div harea.hasDerivAt (areaSq_pos (g 0) v).ne'

end Petersen.MetricFamily
