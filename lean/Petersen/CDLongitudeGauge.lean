import Petersen.LongitudeRotation
import Petersen.OddAngularFields
import Petersen.AngularSchurMixed

/-! # The actual quadratic graph test of the two principal odd cd tensors -/

noncomputable section
open Matrix Filter Topology
open scoped Matrix ContDiff
namespace Petersen.GaugeComparison
open AngularVariation AngularChart FlatCoordinates Background Perturbation LocalComparison RotationExpansion
local notation "T" => Background.Total
set_option synthInstance.maxSize 20000

def killingSlope (t : ℝ) : Angle →L[ℝ] ℝ :=
  (1/(2*(1+2*t))) • ((ContinuousLinearMap.fst ℝ ℝ ℝ)+(ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem killingSlope_apply (t : ℝ) (a : Angle) : killingSlope t a=(a.1+a.2)/(2*(1+2*t)) := by
  change (1/(2*(1+2*t)))*(a.1+a.2)=_
  ring

theorem killingForm_on_axis {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) {x : E₄}
    (hx : x∈fixed reflectCoords) (U : E₄) : killingForm P b b ht x U = killingSlope t (readAngle U) := by
  obtain ⟨z,v⟩:=x; obtain rfl : v=0 := (fixed_iff _).1 hx
  obtain ⟨u,v⟩:=U
  let Q := param P b (z,0)
  have hq : Equatorial Q b := equatorial_param hp z
  have hbb : Reflection.reflect b b= -b := by rw [Reflection.reflect_apply,hq.axis_unit,mul_one]; module
  have hk : Reflection.both b (rotation Q b)=rotation Q b := by
    apply Prod.ext <;> simp [Reflection.both,Reflection.reflect_apply,rotation]
  have hl : Reflection.both b (v 0 • b,v 1 • b)= -(v 0 • b,v 1 • b) := by
    apply Prod.ext
    · change Reflection.reflect b (v 0 • b)= -(v 0 • b); simp [hbb]
    · change Reflection.reflect b (v 1 • b)= -(v 1 • b); simp [hbb]
  have hv : flat Q ht (rotation Q b) (v 0 • b,v 1 • b)=0 := Reflection.metric_even_odd hq _ _ hk hl ht
  unfold killingForm
  rw [show ((u,v):E₄)=(u,0)+(0,v) by simp,map_add,map_add,angular_differential hp,latitude_differential,hv,add_zero,
    rotation_flat_angular hq ht,hq.axis_unit,mul_one,killingSlope_apply]
  rw [show ((u,0):E₄)+(0,v)=(u,v) by simp]
  rfl

/-- The components to which the two-axis rotation comparison applies, with scalar
weights normalized so that their coefficients in the original perturbation are
2 c bz and d bz respectively. -/
def cdGaugeField (P : T) (b : Vec) {t : ℝ} (ht : 0<t) (c d : ℝ) : MetricField := fun x=>
  let Q := param P b x
  let K := fun w=>flat Q ht (rotation Q w)
  let Z := c • sym (K (transverseAxis b ez)) (K b) +
    d • sym (K (transverseAxis b ex)) (flat Q ht (V Q b))
  Z.toContinuousBilinearMap.bilinearComp (fderiv ℝ (param P b) x) (fderiv ℝ (param P b) x)

theorem cdGaugeField_apply (P : T) (b : Vec) {t : ℝ} (ht : 0<t) (c d : ℝ) (x U W : E₄) :
    cdGaugeField P b ht c d x U W =
      c*product (killingForm P b (transverseAxis b ez) ht) (killingForm P b b ht) x U W+
      d*product (killingForm P b (transverseAxis b ex) ht) (verticalForm P b ht) x U W := by
  let Q := param P b x
  let K := fun w=>flat Q ht (rotation Q w)
  let u:=fderiv ℝ (param P b) x U
  let v:=fderiv ℝ (param P b) x W
  change (c • sym (K (transverseAxis b ez)) (K b)+d • sym (K (transverseAxis b ex)) (flat Q ht (V Q b))) u v=_
  simp [product,killingForm,verticalForm,sym_apply,Q,K,u,v]; ring

theorem cdGaugeField_smooth (P : T) (b : Vec) {t : ℝ} (ht : 0<t) (c d : ℝ) :
    ContDiff ℝ ∞ (cdGaugeField P b ht c d) := by
  apply contDiff_clm_apply_iff.mpr; intro U; apply contDiff_clm_apply_iff.mpr; intro W
  simp only [cdGaugeField_apply,product]
  have hK (w : Vec) (u : E₄) := killingForm_smooth P b w ht u
  have hV (u : E₄) := verticalForm_smooth P b ht u
  fun_prop

def cdGaugeSlope (b : Vec) (t c d : ℝ) : Angle →L[ℝ] Vec :=
  (c • killingSlope t).smulRight (transverseAxis b ez)+(d • verticalSlope t).smulRight (transverseAxis b ex)

/-- Exact two-parameter graph minimum, with both the curvature and the
stationary graph evaluated in the same angular coordinates as the Schur family. -/
theorem cdGauge_reduced {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (hgen : (P.1 ⬝ᵥ P.2)^2<1)
    (c d : ℝ) {r : ℝ} (hr : 0<r) :
    let G := rawMetric (metricField P b t) (cdGaugeField P b ht c d)
    let h := gramEntry (torusPoint P b) (cdGaugeSlope b t c d) ht
    iteratedDeriv 2 (longitudeMinimum G r) 0/2=operator (-(h X X)) (-(h Y Y)) (-(h X Y)) 0 := by
  intro G h
  let η : LocalComparison.Form := fun x u=>c*killingForm P b b ht x u
  let ξ : LocalComparison.Form := fun x u=>d*verticalForm P b ht x u
  have h₀:=metricField_smooth P b ht
  have h₂:=cdGaugeField_smooth P b ht c d
  have h₁ : slice (timeD G) 0=product (killingForm P b (transverseAxis b ez) ht) η+
      product (killingForm P b (transverseAxis b ex) ht) ξ := by
    rw [show slice (timeD G) 0=_ from rawMetric_first h₀ h₂]
    funext x u w
    simp only [tensor,cdGaugeField_apply,product,Pi.add_apply,η,ξ]
    ring
  have hh := twoAxis_longitude hp (transverseAxis_perp hp.axis_unit ez) (transverseAxis_perp hp.axis_unit ex)
    ht hgen (rawMetric_smooth h₀ h₂) (rawMetric_zero _ _) (c • killingSlope t) (d • verticalSlope t) η ξ
    (fun u=>(differentiable_const c).mul ((killingForm_smooth P b b ht u).differentiable (by simp)))
    (fun u=>(differentiable_const d).mul ((verticalForm_smooth P b ht u).differentiable (by simp)))
    (fun x hx u=>by simp [η,killingForm_on_axis hp ht hx u])
    (fun x hx u=>by simp [ξ,verticalForm_on_torus hp ht hx u]) h₁ hr
  simpa only [rawMetric_second h₀ h₂,zero_sub,h,cdGaugeSlope,G] using hh

end Petersen.GaugeComparison
