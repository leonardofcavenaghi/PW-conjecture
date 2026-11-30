import Petersen.CDTiltOmission
import Petersen.MixedSchurCD

/-! # Exact parallel and transverse parts of the genuine mixed cd angular comparison -/

noncomputable section
open Matrix
open scoped Matrix ContDiff
namespace Petersen.GaugeComparison
open Background AngularChart AngularVariation FlatCoordinates Perturbation MetricFamily

def cdGram (P : Background.Total) (b : Vec) {t : ℝ} (ht : 0<t) (d : ℝ) :=
  gramEntry (torusPoint P b) (cdGaugeSlope b t (2*(ez ⬝ᵥ b)) (d*(ez ⬝ᵥ b))) ht

theorem cdGram_mixed {P : Background.Total} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (U W q : Angle) :
    let Q:=torusPoint P b q
    let k:=flat Q ht (rotation Q b)
    let v:=flat Q ht (V Q b)
    (cdGram P b ht 1 U W q-cdGram P b ht (-1) U W q)/2=
      (ez ⬝ᵥ b)^2*metric Q ht (rotation Q (transverseAxis b ez)) (rotation Q (transverseAxis b ex))*
      sym k v (angular Q b U.1 U.2) (angular Q b W.1 W.2) := by
  intro Q k v
  have hQ : Equatorial Q b:=equatorial_param hp (angleVector q)
  let A:=transverseAxis b ez
  let B:=transverseAxis b ex
  let z:=ez ⬝ᵥ b
  have hg (d : ℝ) (x : Angle) : cdGaugeSlope b t (2*z) (d*z) x=((2*z)*killingSlope t x) • A+((d*z)*verticalSlope t x) • B := rfl
  have he:=metric_symmetric Q ht (rotation Q B) (rotation Q A)
  simp only [←Cheeger.ambientForm_apply ht] at he
  have h (d : ℝ) : cdGram P b ht d U W q=
      Cheeger.ambientForm t Q (rotation Q (((2*z)*killingSlope t U) • A+((d*z)*verticalSlope t U) • B))
        (rotation Q (((2*z)*killingSlope t W) • A+((d*z)*verticalSlope t W) • B))/4 := by
    change metric Q ht (rotation Q (cdGaugeSlope b t (2*z) (d*z) U)) (rotation Q (cdGaugeSlope b t (2*z) (d*z) W))/4=_
    rw [hg,hg,Cheeger.ambientForm_apply ht]
  rw [h,h]
  change _=(z^2*metric Q ht (rotation Q A) (rotation Q B))*sym k v _ _
  simp only [k,v,sym_apply,V_flat_angular hQ ht,rotation_flat_angular hQ ht,hQ.axis_unit,mul_one,←Cheeger.ambientForm_apply ht,
    map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,he,killingSlope_apply,verticalSlope_apply]
  ring

def cdHorizontalFactor (b : Vec) (t : ℝ) (U W : Angle) := horizontalScale t U.1*horizontalScale t W.1*(ez ⬝ᵥ b)
def cdParallel (b : Vec) (t : ℝ) (U W : Angle) :=
  (ez ⬝ᵥ b)^3*(ex ⬝ᵥ b)/(1+2*t) *
    (((U.1+U.2)/(2*(1+2*t))*verticalSlope t W+verticalSlope t U*((W.1+W.2)/(2*(1+2*t))))/2)+
    cdHorizontalFactor b t U W*(ex ⬝ᵥ b)*((ez ⬝ᵥ b)^2/(2*(1+2*t)))

def cdTransverseScalar (P : Background.Total) (b : Vec) {t : ℝ} (ht : 0<t) (q : Angle) :=
  let Q:=torusPoint P b q
  let z:=transverseAxis b ez
  metric Q ht (rotation Q z) (V Q z)

/-- Removing the two principal Gram terms from the actual second metric leaves a
parallel tensor and a scalar transverse pairing with the explicit bx factor. -/
theorem cd_remainder_entry {P : Background.Total} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (f : Petersen.Total → CorrectionValues) (hf : SmoothCorrections f) (U W q : Angle) :
    ((secondAngular hp ht ⟨0,0,1,1⟩ f U W q-cdGram P b ht 1 U W q)-
      (secondAngular hp ht ⟨0,0,1,-1⟩ f U W q-cdGram P b ht (-1) U W q))/2=
      cdParallel b t U W+(ex ⬝ᵥ b)*(cdHorizontalFactor b t U W*cdTransverseScalar P b ht q) := by
  let p:=sphereParam hp (angleInclude q)
  let Q:=torusPoint P b q
  have hq : Equatorial Q b:=equatorial_param hp (angleVector q)
  have hP : Cheeger.ambientPoint p=Q := sphereParam_ambient hp _
  have hq' : Equatorial (Cheeger.ambientPoint p) b:=hP ▸ hq
  let A : Amplitudes:=⟨0,0,0,0⟩
  have row (u v : ℝ) := cd_schur_entry p hq' ht A f ex ez u v
  simp only [hP] at row
  have h₁:=mixed_cd_second hp ht f hf U W q
  have h₂:=cdGram_mixed hp ht U W q
  have h₃:=mixed_gram_difference hq ht ez ex U W
  dsimp only at h₁ h₂ h₃ row
  have hs (u v : ℝ) : Schur.pair (verticalBlock ht A f 0 p)⁻¹
      (verticalRow p (horizontalAngular Q b t u) (cTerm Q ht ez)) (verticalRow p (horizontalAngular Q b t v) (dTerm Q ht ex ez))=
      horizontalScale t u*horizontalScale t v*(ez ⬝ᵥ b)*(ex ⬝ᵥ b)/2 * ((ez ⬝ᵥ b)^2/(2*(1+2*t)))+
      horizontalScale t u*horizontalScale t v*(ez ⬝ᵥ b)*(ex ⬝ᵥ b)/2 * cdTransverseScalar P b ht q := by
    exact row u v
  dsimp only [mixedGram] at h₁
  rw [hs,hs] at h₁
  simp only [cdParallel,cdHorizontalFactor]
  dsimp only [dTerm] at h₁
  linear_combination h₁-h₂+h₃

end Petersen.GaugeComparison
