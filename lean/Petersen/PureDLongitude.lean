import Petersen.LongitudeRotation
import Petersen.ActualAngularQuadratic
import Petersen.VerticalGaugeAssembly

/-! # The pure d² coefficient of the actual graph infimum vanishes on the equator -/

noncomputable section
open Manifold Filter Topology Matrix
open scoped Matrix ContDiff
namespace Petersen.GaugeComparison
open AngularVariation AngularChart FlatCoordinates Background Perturbation MetricFamily RotationExpansion LocalComparison
local notation "T" => Background.Total

private theorem pureD_tangent_coeff {P : T} (hp : Equatorial P ez) {t : ℝ} (ht : 0<t)
    (d : ℝ) (f : Petersen.Total → CorrectionValues) (hf : SmoothCorrections f) (U W q : Angle) :
    let Q := torusPoint P ez q
    let v := flat Q ht (V Q ez)
    secondAngular hp ht (pureD d) f U W q = d^2/4*metric Q ht (rotation Q ex) (rotation Q ex)*
      sym v v (angular Q ez U.1 U.2) (angular Q ez W.1 W.2) := by
  intro Q v
  let x:=angleInclude q
  let p:=sphereParam hp x
  let A:=mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) x
  have hP : Cheeger.ambientPoint p=Q := sphereParam_ambient hp x
  have hD (V : Angle) : Cheeger.ambientD p (A (angleInclude V))=angular Q ez V.1 V.2 :=
    (sphereParam_differential hp x (angleInclude V)).trans (angular_differential hp (angleVector q) (angleVector V))
  have htan (V : Angle) : Cheeger.ambientD p (A (angleInclude V))∈angularPlane (Cheeger.ambientPoint p) ez :=
    mem_angularPlane.mpr ⟨_,_,by rw [hP,hD]⟩
  have hq : Equatorial (Cheeger.ambientPoint p) ez := hP ▸ equatorial_param hp (angleVector q)
  let u:=A (angleInclude U)
  let w:=A (angleInclude W)
  have he : (fun s=>assembled ht (pureD d) f s p u w) =ᶠ[𝓝 0] fun s=>prescribed ht (pureD d) f s p u w := by
    filter_upwards [eventually_vert_positive ht (pureD d) hf] with s hs
    exact pureD_assembled_angular ht _ f s hf hs p hq _ _ (htan U) (htan W)
  change iteratedDeriv 2 (fun s=>assembled ht (pureD d) f s p u w) 0/2=_
  rw [he.iteratedDeriv_eq 2]
  have h := polynomial_coeff (Cheeger.totalPair ht p u w) (first (Cheeger.ambientPoint p) ht (pureD d) (Cheeger.ambientD p u) (Cheeger.ambientD p w))
    (second (Cheeger.ambientPoint p) ht (pureD d) (f p) (Cheeger.ambientD p u) (Cheeger.ambientD p w))
    (third (Cheeger.ambientPoint p) ht (f p) (Cheeger.ambientD p u) (Cheeger.ambientD p w)) (2:Fin 4)
  change iteratedDeriv 2 (fun s=>prescribed ht (pureD d) f s p u w) 0/↑(2:ℕ).factorial=
    second (Cheeger.ambientPoint p) ht (pureD d) (f p) (Cheeger.ambientD p u) (Cheeger.ambientD p w) at h
  simp only [Nat.factorial_two,Nat.cast_ofNat] at h
  rw [h,hP,show Cheeger.ambientD p u=_ from hD U,show Cheeger.ambientD p w=_ from hD W]
  simp [pureD,second,v]

/-- On every generic phase of the distinguished torus, the actual d-ray quadratic
minimum is zero for every graph radius, amplitude d, and smooth correction field. -/
theorem pureD_longitude_zero {P : T} (hp : Equatorial P ez) {t : ℝ} (ht : 0<t) (hgen : (P.1 ⬝ᵥ P.2)^2<1)
    (d : ℝ) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) {G : Family}
    (hs : ContDiff ℝ ∞ G) (hG : ChartRealizes hp ht (pureD d) f G) {r : ℝ} (hr : 0<r) :
    iteratedDeriv 2 (longitudeMinimum G r) 0/2=0 := by
  let θ : LocalComparison.Form := fun x u=>d*verticalForm P ez ht x u
  let η : LocalComparison.Form := fun _ _=>0
  have hw : ex ⬝ᵥ ez=0 := by norm_num [ex,ez,dotProduct,Fin.sum_univ_three]; exact Or.inl rfl
  have h₁ : slice (timeD G) 0=product (killingForm P ez ex ht) θ+product (killingForm P ez (0:Vec) ht) η := by
    rw [hG.first_field hf hs]
    funext x u v
    change first (param P ez x) ht (pureD d) (fderiv ℝ (param P ez) x u) (fderiv ℝ (param P ez) x v)=_
    simp [first,pureD,product,killingForm,θ,η,verticalForm,sym_apply]
    ring
  have h := twoAxis_longitude hp hw (show (0:Vec) ⬝ᵥ ez=0 by simp) ht hgen hs hG.background
    (d • verticalSlope t) 0 θ η (fun u=>(differentiable_const d).mul ((verticalForm_smooth P ez ht u).differentiable (by simp))) (fun _=>differentiable_const _)
    (fun x hx u=>by simp [θ,verticalForm_on_torus hp ht hx u]) (fun _ _ _=>rfl) h₁ hr
  let D := (d • verticalSlope t).smulRight ex+(0:Angle →L[ℝ] ℝ).smulRight (0:Vec)
  have he (U W : Angle) : angularCoefficient G 0 angleInclude U W=gramEntry (torusPoint P ez) D ht U W := by
    rw [hG.second_field hs]
    funext q
    rw [pureD_tangent_coeff hp ht d f hf]
    have hz := vertical_channel_gram hp ex ht q U W
    let Q := torusPoint P ez q
    let u := angular Q ez U.1 U.2
    let w := angular Q ez W.1 W.2
    let K := rotation Q ex
    let v := flat Q ht (V Q ez)
    change metric Q ht K K/4*sym v v u w=metric Q ht K K*(verticalSlope t U*verticalSlope t W)/4 at hz
    have hd (z : Angle) : D z=(d*verticalSlope t z) • ex := by simp [D]
    simp only [gramEntry,hd,map_smul,←Cheeger.ambientForm_apply ht,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change d^2/4*Cheeger.ambientForm t Q K K*sym v v u w=(d*verticalSlope t W)*(d*verticalSlope t U*Cheeger.ambientForm t Q K K)/4
    rw [Cheeger.ambientForm_apply ht]
    linear_combination d^2*hz
  change iteratedDeriv 2 _ _/2=operator (angularCoefficient G 0 angleInclude X X-gramEntry _ D ht X X)
    (angularCoefficient G 0 angleInclude Y Y-gramEntry _ D ht Y Y) (angularCoefficient G 0 angleInclude X Y-gramEntry _ D ht X Y) 0 at h
  simpa only [he,sub_self,operator,iteratedFDeriv_zero,Pi.zero_apply,ContinuousMultilinearMap.zero_apply,zero_add,add_zero,zero_div,sub_zero] using h

end Petersen.GaugeComparison
