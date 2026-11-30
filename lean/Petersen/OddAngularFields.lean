import Petersen.PolarizedLinearMetric
import Petersen.MixedGaugeParity

/-! # The physical odd first tensor in the actual angular-chart quadratic formula -/

noncomputable section
open Matrix Filter Topology
open scoped Matrix ContDiff
namespace Petersen.GaugeComparison
open AngularChart AngularVariation FlatCoordinates Background Perturbation MetricFamily
local notation "T" => Background.Total
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100

/-- The raw reduced curvature of a first field with parallel torus restriction
equals that of its odd part, on any graph ball of positive radius. -/
theorem raw_odd_eq {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (hgen : (P.1 ⬝ᵥ P.2)^2<1) {H : MetricField} (hs : ContDiff ℝ ∞ H)
    (hpar : ParallelRestriction (fixed reflectCoords) (tensor H)) {r : ℝ} (hr : 0<r) :
    iteratedDeriv 2 (longitudeMinimum (rawMetric (metricField P b t) H) r) 0/2=
      iteratedDeriv 2 (longitudeMinimum (rawMetric (metricField P b t) (oddField H)) r) 0/2 := by
  let F (_ : Fin 1) := H
  obtain ⟨L,hL⟩ := raw_reduction_odd hp ht hgen (H:=F) (fun _=>hs) (fun _=>hpar)
  let w : Fin 1 → ℝ := fun _=>1
  have h₁ : weightedField F (w,w)=H := by
    funext x
    simp only [weightedField,Fin.sum_univ_one,w,F,one_smul,Pi.add_apply,oddField,evenField,Pi.smul_apply]
    apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
    simp [Pi.sub_apply]; ring
  have h₂ : weightedField F (0,w)=oddField H := by simp [weightedField,w,F]
  simpa only [h₁,h₂] using (hL (w,w) r hr).trans (hL (0,w) r hr).symm

private theorem parallel_original {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (a : Amplitudes) :
    ParallelRestriction (fixed reflectCoords) (tensor (firstField P b ht a)) := by
  rintro ⟨u,v⟩ hu ⟨w,n⟩ hw ⟨x,y⟩ hx
  obtain rfl : v=0 := (fixed_iff _).1 hu
  obtain rfl : n=0 := (fixed_iff _).1 hw
  obtain rfl : y=0 := (fixed_iff _).1 hx
  change first (param P b (x,0)) ht a (fderiv ℝ (param P b) (x,0) (u,0)) (fderiv ℝ (param P b) (x,0) (w,0)) =
    first (param P b (0,0)) ht a (fderiv ℝ (param P b) (0,0) (u,0)) (fderiv ℝ (param P b) (0,0) (w,0))
  simp only [angular_differential hp,first_on_torus (equatorial_param hp _) ht]

theorem actual_quadratic_odd {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (hgen : (P.1 ⬝ᵥ P.2)^2<1)
    {a : Amplitudes} {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) {G : Family}
    (hG : ChartRealizes hp ht a f G) (hs : ContDiff ℝ ∞ G) {r : ℝ} (hr : 0<r) :
    iteratedDeriv 2 (longitudeMinimum G r) 0/2 =
      iteratedDeriv 2 (longitudeMinimum (rawMetric (metricField P b t) (oddField (firstField P b ht a))) r) 0/2+
      operator (secondAngular hp ht a f X X) (secondAngular hp ht a f Y Y) (secondAngular hp ht a f X Y) 0 := by
  rw [actual_quadratic_decomposition hp ht hgen hf hG hs hr,
    raw_odd_eq hp ht hgen (firstField_smooth P b ht a) (parallel_original hp ht a) hr]

/-- The exact odd first tensor in angular coordinates for all four amplitudes,
including the bx-times-transverse-ez error in the d-channel. -/
theorem odd_firstField_apply {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (a : Amplitudes) (x U W : E₄) :
    let Q := param P b x
    let u := fderiv ℝ (param P b) x U
    let w := fderiv ℝ (param P b) x W
    let K := fun e=>flat Q ht (rotation Q e)
    let v := fun e=>flat Q ht (V Q e)
    oddField (firstField P b ht a) x U W =
      a.A*(b ⬝ᵥ ex)*tensorAWith Q ht b u w + a.B*(b ⬝ᵥ ey)*tensorBWith Q ht b u w+
      a.c*(2*(ez ⬝ᵥ b))*sym (K (transverseAxis b ez)) (K b) u w+
      a.d*((ez ⬝ᵥ b)*sym (K (transverseAxis b ex)) (v b) u w+(ex ⬝ᵥ b)*sym (K b) (v (transverseAxis b ez)) u w) := by
  intro Q u w K v
  have ha := (tensors_reflection_parts hp.axis_unit Q u w ht ex).1
  have hb := (tensors_reflection_parts hp.axis_unit Q u w ht ey).2.1
  have hcd := cd_odd_components hp.axis_unit Q u w ht ex ez
  simp only [tensorAWith_ex,tensorBWith_ey] at ha hb
  change (1/2:ℝ)*(first Q ht a u w-first (param P b (reflectCoords x)) ht a
    (fderiv ℝ (param P b) (reflectCoords x) (reflectCoords U)) (fderiv ℝ (param P b) (reflectCoords x) (reflectCoords W)))=_
  rw [reflection_param hp,reflection_deriv hp,reflection_deriv hp]
  simp only [first,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  obtain ⟨hc,hd⟩ := hcd
  dsimp only at ha hb hc hd
  dsimp only [Q,u,w,K,v] at *
  linear_combination a.A*ha+a.B*hb+a.c*hc+a.d*hd

end Petersen.GaugeComparison
