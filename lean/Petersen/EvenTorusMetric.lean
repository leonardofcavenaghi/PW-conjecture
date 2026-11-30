import Petersen.AngularChartConnection
import Petersen.LinearCoordinates
import Petersen.SmoothFamilyTensors
import Petersen.ReflectionTensors

/-! # The reflection-even first deformation has flat stationary torus planes -/

noncomputable section
namespace Petersen.AngularChart
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100
open FlatCoordinates Background Matrix Perturbation MetricFamily
open scoped ContDiff

def reflectedField (H : MetricField) : MetricField := fun x=>(H (reflectCoords x)).bilinearComp reflectCoords reflectCoords

def evenField (H : MetricField) : MetricField := (1/2:ℝ) • (H+reflectedField H)
def oddField (H : MetricField) : MetricField := (1/2:ℝ) • (H-reflectedField H)

private theorem reflected_apply (H : MetricField) (x u v : E₄) :
    reflectedField H x u v=H (reflectCoords x) (reflectCoords u) (reflectCoords v) := rfl

theorem evenField_invariant (H : MetricField) (x u v : E₄) :
    evenField H (reflectCoords x) (reflectCoords u) (reflectCoords v)=evenField H x u v := by
  change (1/2:ℝ) • (H (reflectCoords x) (reflectCoords u) (reflectCoords v)+
      H (reflectCoords (reflectCoords x)) (reflectCoords (reflectCoords u)) (reflectCoords (reflectCoords v))) =
    (1/2:ℝ) • (H x u v+H (reflectCoords x) (reflectCoords u) (reflectCoords v))
  simp only [reflectCoords_apply,neg_neg,add_comm]

theorem evenField_smooth {H : MetricField} (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (evenField H) := by
  apply contDiff_const.smul (hH.add _)
  apply contDiff_clm_apply_iff.mpr; intro a
  apply contDiff_clm_apply_iff.mpr; intro b
  exact (((hH.comp reflectCoords.contDiff).clm_apply contDiff_const).clm_apply contDiff_const)

def firstField (p : Background.Total) (b : Background.Vec) {t : ℝ} (ht : 0<t) (a : Amplitudes) : MetricField :=
  fun x=>(first (param p b x) ht a).toContinuousBilinearMap.bilinearComp
    (fderiv ℝ (param p b) x) (fderiv ℝ (param p b) x)

theorem firstField_smooth (p : Background.Total) (b : Background.Vec) {t : ℝ} (ht : 0<t) (a : Amplitudes) :
    ContDiff ℝ ∞ (firstField p b ht a) := by
  apply contDiff_clm_apply_iff.mpr; intro u
  apply contDiff_clm_apply_iff.mpr; intro v
  have hd (w : E₄) := ((param_smooth p b).fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=w))
  exact contMDiff_iff_contDiff.mp (smooth_first ht a (contMDiff_iff_contDiff.mpr (param_smooth p b))
    (contMDiff_iff_contDiff.mpr (hd u)) (contMDiff_iff_contDiff.mpr (hd v)))

private theorem first_parallel {p : Background.Total} {b : Background.Vec} (hp : Equatorial p b)
    {t : ℝ} (ht : 0<t) (a : Amplitudes) : ParallelRestriction (fixed reflectCoords) (tensor (firstField p b ht a)) := by
  rintro ⟨u,v⟩ hu ⟨w,n⟩ hw ⟨x,y⟩ hx
  obtain rfl : v=0 := (fixed_iff _).1 hu
  obtain rfl : n=0 := (fixed_iff _).1 hw
  obtain rfl : y=0 := (fixed_iff _).1 hx
  change first (param p b (x,0)) ht a (fderiv ℝ (param p b) (x,0) (u,0)) (fderiv ℝ (param p b) (x,0) (w,0)) =
    first (param p b (0,0)) ht a (fderiv ℝ (param p b) (0,0) (u,0)) (fderiv ℝ (param p b) (0,0) (w,0))
  simp only [angular_differential hp,first_on_torus (equatorial_param hp _) ht]

/-- The curvature functional whose reduced quadratic part is Q_b(h⁺).
It uses the actual complete first tensor of the paper before projecting
to its reflection-even part. -/
def evenTest (p : Background.Total) (b : Background.Vec) {t : ℝ} (ht : 0<t) (a : Amplitudes) (q : ℝ) : MetricField :=
  metricField p b t+q • evenField (firstField p b ht a)

theorem evenTest_smooth (p : Background.Total) (b : Background.Vec) {t : ℝ} (ht : 0<t) (a : Amplitudes) (q : ℝ) :
    ContDiff ℝ ∞ (evenTest p b ht a q) := (metricField_smooth p b ht).add (contDiff_const.smul (evenField_smooth (firstField_smooth p b ht a)))

theorem evenTest_invariant {p : Background.Total} {b : Background.Vec} (hp : Equatorial p b)
    {t : ℝ} (ht : 0<t) (a : Amplitudes) (q : ℝ) (x u v : E₄) :
    evenTest p b ht a q (reflectCoords x) (reflectCoords u) (reflectCoords v)=evenTest p b ht a q x u v := by
  change metricField p b t _ _ _+q*evenField _ _ _ _=metricField p b t x u v+q*evenField _ x u v
  rw [reflection_metric hp ht,evenField_invariant]

private theorem evenTest_parallel {p : Background.Total} {b : Background.Vec} (hp : Equatorial p b)
    {t : ℝ} (ht : 0<t) (a : Amplitudes) (q : ℝ) : ParallelRestriction (fixed reflectCoords) (tensor (evenTest p b ht a q)) := by
  intro u hu v hv x hx
  let H := firstField p b ht a
  change metricField p b t x u v+q*((1/2:ℝ)*(H x u v+H (reflectCoords x) (reflectCoords u) (reflectCoords v))) =
    metricField p b t 0 u v+q*((1/2:ℝ)*(H 0 u v+H (reflectCoords 0) (reflectCoords u) (reflectCoords v)))
  have hg := parallel_metric hp ht u hu v hv x hx
  have hh := first_parallel hp ht a u hu v hv x hx
  change metricField p b t x u v=metricField p b t 0 u v at hg
  change H x u v=H 0 u v at hh
  rw [mem_fixed.mp hx,mem_fixed.mp hu,mem_fixed.mp hv,map_zero,hh,hg]

theorem evenTest_flat {p : Background.Total} {b : Background.Vec} (hp : Equatorial p b)
    {t : ℝ} (ht : 0<t) (a : Amplitudes) (q : ℝ) {x X Y : E₄}
    (hx : x ∈ fixed reflectCoords) (hX : X ∈ fixed reflectCoords) (hY : Y ∈ fixed reflectCoords) :
    coordinateCurvature (tensor (evenTest p b ht a q)) x X Y=0 := by
  apply curvature_zero (G:=evenTest p b ht a q) _ (fun z=>by simp [reflectCoords_apply])
    (evenTest_invariant hp ht a q) (evenTest_parallel hp ht a q) hx hX hY
  exact fun _ _=>((evenTest_smooth p b ht a q).clm_apply contDiff_const).clm_apply contDiff_const

def reflectionEquiv : E₄ ≃L[ℝ] E₄ :=
  (ContinuousLinearEquiv.refl ℝ E₂).prodCongr (ContinuousLinearEquiv.neg ℝ)

theorem even_curvature_reflected {G : MetricField} {x : E₄} (hx : x∈fixed reflectCoords)
    (hG : DifferentiableAt ℝ G x) (hi : ∀ z u v,G (reflectCoords z) (reflectCoords u) (reflectCoords v)=G z u v)
    (X Y : E₄) : coordinateCurvature (tensor G) x (reflectCoords X) (reflectCoords Y)=coordinateCurvature (tensor G) x X Y := by
  have he : ChartCurvature.pull reflectionEquiv G = tensor G := by
    funext z u v
    simpa only [ChartCurvature.pull,reflectionEquiv.fderiv] using hi z u v
  have hz : reflectionEquiv x=x := mem_fixed.mp hx
  have h := LinearCoordinates.curvature_pull reflectionEquiv x (hz ▸ hG) X Y
  rw [he,hz] at h
  exact h.symm

/-- A differentiable graph objective invariant under reversing its normal
coordinates has zero derivative at the central plane. -/
theorem even_fderiv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (h : ∀ x,f (-x)=f x) : fderiv ℝ f 0=0 := by
  by_cases hd : DifferentiableAt ℝ f 0
  · let L : E →L[ℝ] E := -(ContinuousLinearMap.id ℝ E)
    have he : f ∘ L=f := funext h
    have hL : L 0=0 := map_zero _
    have hcomp : HasFDerivAt (f ∘ L) ((fderiv ℝ f 0).comp L) 0 :=
      (show HasFDerivAt f (fderiv ℝ f 0) (L 0) by rw [hL]; exact hd.hasFDerivAt).comp 0 L.hasFDerivAt
    rw [he] at hcomp
    ext v
    have eqv := congrArg (fun l : E →L[ℝ] ℝ=>l v) hcomp.fderiv
    change fderiv ℝ f 0 v = fderiv ℝ f 0 (-v) at eqv
    rw [map_neg] at eqv
    change fderiv ℝ f 0 v=0
    linarith
  · exact fderiv_zero_of_not_differentiableAt hd

def normalGraph (G : MetricField) (x : E₄) (U W : E₂) (v : E₂×E₂) :=
  coordinateCurvature (tensor G) x (U,v.1) (W,v.2)

theorem evenTest_graph_stationary {p : Background.Total} {b : Background.Vec} (hp : Equatorial p b)
    {t : ℝ} (ht : 0<t) (a : Amplitudes) (q : ℝ) {x : E₄} (hx : x∈fixed reflectCoords) (U W : E₂) :
    fderiv ℝ (normalGraph (evenTest p b ht a q) x U W) 0=0 :=
  even_fderiv_zero fun v=>even_curvature_reflected hx ((evenTest_smooth p b ht a q).differentiable (by simp) x)
    (evenTest_invariant hp ht a q) (U,v.1) (W,v.2)

end Petersen.AngularChart
