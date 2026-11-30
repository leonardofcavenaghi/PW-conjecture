import Petersen.CDTiltFamily

/-! # Ignoring the bx times transverse-ez odd field preserves the first tilt jet -/

noncomputable section
open Matrix Filter Topology
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation FlatCoordinates Background Perturbation MetricFamily MixedHalfTurn
local notation "T" => Background.Total
set_option synthInstance.maxSize 20000

def cdPrincipalWeights (b : Vec) (c d : ℝ) : CDWeights := (2*c*(ez ⬝ᵥ b),d*(ez ⬝ᵥ b),0)
def cdAllWeights (b : Vec) (c d : ℝ) : CDWeights := (2*c*(ez ⬝ᵥ b),d*(ez ⬝ᵥ b),(d*(ex ⬝ᵥ b)) • transverseAxis b ez)

private theorem vertical_smul_left (P : T) {t : ℝ} (ht : 0<t) (e : Vec) (k : ℝ) (u : T) :
    flat P ht (V P (k • e)) u=k*flat P ht (V P e) u := by
  have hv : V P (k • e)=k • V P e := by apply Prod.ext <;> simp [V]
  change metric P ht _ _=k*metric P ht _ _
  simp only [hv,←Cheeger.ambientForm_apply ht,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]

private theorem cd_all_ray {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (c d s : ℝ) :
    cdTestField P b ht (s • cdAllWeights b c d)=fun x=>rawMetric (metricField P b t)
      (oddField (firstField P b ht ⟨0,0,c,d⟩)) (s,x) := by
  funext x; apply ContinuousLinearMap.ext; intro U; apply ContinuousLinearMap.ext; intro W
  change cdTestField P b ht _ x U W=metricField P b t x U W+s*oddField (firstField P b ht ⟨0,0,c,d⟩) x U W
  rw [cdTestField_apply,metricField_apply P b ht,odd_firstField_apply hp ht]
  simp only [cdAllWeights,Prod.smul_mk,smul_eq_mul,sym_apply,vertical_smul_left,smul_smul,zero_mul,zero_add]
  ring

private theorem cd_principal_ray (P : T) (b : Vec) {t : ℝ} (ht : 0<t) (c d s : ℝ) :
    cdTestField P b ht (s • cdPrincipalWeights b c d)=fun x=>rawMetric (metricField P b t)
      (cdGaugeField P b ht (2*c*(ez ⬝ᵥ b)) (d*(ez ⬝ᵥ b))) (s,x) := by
  funext x; apply ContinuousLinearMap.ext; intro U; apply ContinuousLinearMap.ext; intro W
  change cdTestField P b ht _ x U W=metricField P b t x U W+s*cdGaugeField P b ht _ _ x U W
  rw [cdTestField_apply,metricField_apply P b ht,cdGaugeField_apply]
  simp only [cdPrincipalWeights,Prod.smul_mk,smul_zero,smul_eq_mul,sym_apply,LocalComparison.product,killingForm,verticalForm]
  have hV (Q : T) (u : T) : flat Q ht (V Q 0) u=0 := by
    change metric Q ht _ _=0; rw [show V Q (0:Vec)=(0:T) by apply Prod.ext <;> simp [V],←Cheeger.ambientForm_apply ht,map_zero,ContinuousLinearMap.zero_apply]
  simp only [hV]; ring

theorem cd_weights_contact (c d : ℝ) (w : Angle) :
    let b:=fun u : ℝ=>axis (u • w)
    cdAllWeights (b 0) c d=cdPrincipalWeights (b 0) c d ∧
    ∃ Z : CDWeights, HasDerivAt (fun u=>cdAllWeights (b u) c d) Z 0 ∧ HasDerivAt (fun u=>cdPrincipalWeights (b u) c d) Z 0 := by
  intro b
  have hb : ContDiff ℝ ∞ b:=axis_smooth.comp (contDiff_id.smul contDiff_const)
  have hb₀ : b 0=ez := by simp [b]
  have hx : ex ⬝ᵥ ez=0 := by norm_num [ex,ez,dotProduct,Fin.sum_univ_three]; exact Or.inl rfl
  have hn : transverseAxis ez ez=0 := by norm_num [transverseAxis,ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  have hax:=dot_smooth (contDiff_const (c:=ex)) hb
  have haz:=dot_smooth (contDiff_const (c:=ez)) hb
  have h₁:=((contDiff_const (c:=2*c)).mul haz).differentiable (by simp) 0
  have h₂:=((contDiff_const (c:=d)).mul haz).differentiable (by simp) 0
  have h₃:=((contDiff_const (c:=d)).mul hax).differentiable (by simp) 0
  have h₄:=(transverse_smooth hb (contDiff_const (c:=ez))).differentiable (by simp) 0
  have he : HasDerivAt (fun u=>(d*(ex ⬝ᵥ b u)) • transverseAxis (b u) ez) 0 0 := by
    simpa only [hb₀,hn,hx,mul_zero,smul_zero,zero_smul,add_zero] using h₃.hasDerivAt.smul h₄.hasDerivAt
  refine ⟨by simp [hb₀,cdPrincipalWeights,cdAllWeights,hx],_,h₁.hasDerivAt.prodMk (h₂.hasDerivAt.prodMk he),?_⟩
  exact h₁.hasDerivAt.prodMk (h₂.hasDerivAt.prodMk (hasDerivAt_const 0 (0:Vec)))

private theorem cdTest_min_eq (v w : Angle) {t : ℝ} (ht : 0<t) (u r s : ℝ) (W : CDWeights) {G : Family}
    (h : cdTestField (points (u • w) v) (axis (u • w)) ht (s • W)=fun x=>G (s,x)) :
    parameterMinimum (cdTest v w ht) r (u,s • W)=longitudeMinimum G r s := by
  have he : parameterSlice (cdTest v w ht) (u,s • W)=slice G s := by
    funext x X Y; exact congrArg (fun M : MetricField=>M x X Y) h
  simp only [parameterMinimum,longitudeMinimum,longitudeGraph_apply,he]

def cdRawTest (q v : Angle) {t : ℝ} (ht : 0<t) (c d : ℝ) :=
  rawMetric (metricField (points q v) (axis q) t) (oddField (firstField (points q v) (axis q) ht ⟨0,0,c,d⟩))
def cdPrincipalTest (q v : Angle) {t : ℝ} (ht : 0<t) (c d : ℝ) :=
  rawMetric (metricField (points q v) (axis q) t) (cdGaugeField (points q v) (axis q) ht (2*c*(ez ⬝ᵥ axis q)) (d*(ez ⬝ᵥ axis q)))

/-- An equality of first tilt jets for the reduced quadratic curvature itself.
The number r is independent of both weights c and d and of all sufficiently small tilts. -/
theorem cd_raw_contact {t : ℝ} (ht : 0<t) (v w : Angle) (hv : genericPhase v) :
    ∃ r : ℝ,0<r ∧ ∀ c d : ℝ,HasDerivAt (fun u : ℝ=>
      iteratedDeriv 2 (longitudeMinimum (cdRawTest (u • w) v ht c d) r) 0/2-
      iteratedDeriv 2 (longitudeMinimum (cdPrincipalTest (u • w) v ht c d) r) 0/2) 0 0 := by
  let F:=cdTest v w ht
  have hbase : parameterSlice F 0=tensor (metricField (points 0 v) (axis 0) t) := by
    funext x U W
    change cdTestField (points ((0:ℝ) • w) v) (axis ((0:ℝ) • w)) ht (0:CDWeights) x U W=_
    rw [zero_smul,cdTestField_apply]
    have hV (Q : T) (u : T) : flat Q ht (V Q 0) u=0 := by change metric Q ht _ _=0; rw [show V Q (0:Vec)=(0:T) by apply Prod.ext <;> simp [V],←Cheeger.ambientForm_apply ht,map_zero,ContinuousLinearMap.zero_apply]
    simp [sym_apply,hV,tensor,metricField_apply _ _ ht]
  obtain ⟨r,hr,Q,hQ,he⟩:=parameter_quadratic_smooth (equatorial 0 v) ht (points_generic 0 v hv) (cdTest_smooth v w ht) hbase
  refine ⟨r,hr,?_⟩
  intro c d
  let b (u : ℝ):=axis (u • w)
  let W₁ (u : ℝ):=cdAllWeights (b u) c d
  let W₀ (u : ℝ):=cdPrincipalWeights (b u) c d
  obtain ⟨h₀,Z,h₁,h₂⟩:=cd_weights_contact c d w
  have hpoint : ((0,W₁ 0):ℝ × CDWeights)=(0,W₀ 0) := Prod.ext rfl h₀
  have hA := (hQ.differentiable (by simp) ((0,W₁ 0):ℝ × CDWeights)).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id 0).prodMk h₁)
  have hB := (hQ.differentiable (by simp) ((0,W₀ 0):ℝ × CDWeights)).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id 0).prodMk h₂)
  have hdiff : HasDerivAt (fun u : ℝ=>Q (u,W₁ u)-Q (u,W₀ u)) 0 0 := by
    simpa only [Function.comp_def,id_eq,hpoint,sub_self] using hA.sub hB
  apply hdiff.congr_of_eventuallyEq
  filter_upwards [he] with u hu
  have ha := hu (W₁ u)
  have hb := hu (W₀ u)
  have ea (s : ℝ) : parameterMinimum F r (u,s • W₁ u)=longitudeMinimum (cdRawTest (u • w) v ht c d) r s :=
    cdTest_min_eq v w ht _ _ _ _ (cd_all_ray (equatorial (u • w) v) ht c d s)
  have eb (s : ℝ) : parameterMinimum F r (u,s • W₀ u)=longitudeMinimum (cdPrincipalTest (u • w) v ht c d) r s :=
    cdTest_min_eq v w ht _ _ _ _ (cd_principal_ray _ _ ht c d s)
  rw [←funext ea,←funext eb]
  exact congrArg₂ (·-·) ha hb

theorem cd_north_raw (v : Angle) {t : ℝ} (ht : 0<t) (c d : ℝ) :
    cdRawTest 0 v ht c d=cdPrincipalTest 0 v ht c d := by
  have hw : cdAllWeights (axis 0) c d=cdPrincipalWeights (axis 0) c d := by
    simpa using (cd_weights_contact c d (0:Angle)).1
  funext z
  obtain ⟨s,x⟩:=z
  have h:=cd_all_ray (equatorial 0 v) ht c d s
  rw [hw] at h
  exact congrFun (h.symm.trans (cd_principal_ray _ _ ht c d s)) x

end Petersen.GaugeComparison
