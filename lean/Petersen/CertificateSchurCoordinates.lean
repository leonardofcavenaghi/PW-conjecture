import Petersen.CertificateAssembledRay
import Petersen.CertificateSchurPolynomial

/-! # The two spatial Taylor jets of the parameter-dependent coordinate metric -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Matrix Jet₂ MetricFamily Filter Topology
open scoped Matrix ContDiff

abbrev TensorEntries := Fin 4 → Fin 4 → ℝ

def mixedEntries (K : TensorEntries) : Block := Matrix.of fun i j => K (iBase i) (iVert j)
def verticalEntries (K : TensorEntries) : Block := Matrix.of fun i j => K (iVert i) (iVert j)
def baseEntries (K : TensorEntries) : Block := Matrix.of fun i j => K (iBase i) (iBase j)

def rayInitial (c s : ℝ) (d : Vec) (t : ℝ) : TensorEntries := fun i j => realMetricRay c s d i j t
def rayLinear (ax : Axis) (c s : ℝ) (d : Vec) (t : ℝ) : TensorEntries :=
  fun i j => realFirstRay ax.channel c s d i j t
def rayQuadratic (ax : Axis) (c s : ℝ) (d : Vec) (t : ℝ) : TensorEntries :=
  fun i j => raySecond ax c s d i j t

def baseConstant (c s : ℝ) (d : Vec) (t : ℝ) : Block := Matrix.of fun i j =>
  ((rayColumn c s d t (iBase i)).1 ⬝ᵥ (rayColumn c s d t (iBase j)).1)/4

def baseLinear (c s : ℝ) (d : Vec) (t : ℝ) : Block :=
  let p := rayPoint c s d t
  let X := rayColumn c s d t
  Matrix.of fun i j => ((Perturbation.ez ⨯₃ p.1) ⬝ᵥ (X (iBase i)).1)*
    ((Perturbation.ez ⨯₃ p.1) ⬝ᵥ (X (iBase j)).1)/16

def baseQuadratic (c s : ℝ) (d : Vec) (t : ℝ) : Block :=
  Matrix.of fun i j=>rayBaseTwo c s d (iBase i) (iBase j) t

/-- Schur assembly in the normalized coordinate columns with the prescribed
pure-axis quadratic tensor and zero cubic correction. The variable `t`
parametrizes position while `q` parametrizes the metric family. -/
def chartSchurMetric (ax : Axis) (c s : ℝ) (d : Vec) (t q : ℝ) (i j : Fin 4) : ℝ :=
  let G := rayInitial c s d t
  let H := rayLinear ax c s d t
  let K := rayQuadratic ax c s d t
  if hi : i.val<2 then
    if hj : j.val<2 then
      let A := blockPolynomial (baseConstant c s d t) (baseLinear c s d t) (baseQuadratic c s d t) q
      let B := blockPolynomial (mixedEntries G) (mixedEntries H) (mixedEntries K) q
      let C := blockPolynomial (verticalEntries G) (verticalEntries H) (verticalEntries K) q
      Schur.upperBlock A B C ⟨i.val,hi⟩ ⟨j.val,hj⟩
    else G i j+q*H i j+q^2*K i j
  else G i j+q*H i j+q^2*K i j

theorem rayQuadratic_symmetric (ax c s d t) (i j : Fin 4) :
    rayQuadratic ax c s d t i j = rayQuadratic ax c s d t j i := by
  unfold rayQuadratic raySecond pureSecond
  ring

theorem rayLinear_symmetric (ax c s d t) (i j : Fin 4) :
    rayLinear ax c s d t i j = rayLinear ax c s d t j i := by
  cases ax <;> simp only [rayLinear,Axis.channel,realFirstRay,firstContraction] <;> ring

theorem rayInitial_symmetric {c s : ℝ} (hc : c^2+s^2=1) (d t) (i j : Fin 4) :
    rayInitial c s d t i j = rayInitial c s d t j i := by
  simp only [rayInitial,realMetricRay_eq_metric hc]
  exact Background.metric_symmetric _ _ _ _

def upper_coeff (ax : Axis) {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ)
    (hn : IsUnit (rayVerticalBlock c s d t).det) :=
  upper_polynomial_coefficients (baseConstant c s d t) (baseLinear c s d t) (baseQuadratic c s d t)
    (rayMixedBlock c s d t) (mixedEntries (rayLinear ax c s d t)) (mixedEntries (rayQuadratic ax c s d t))
    (rayVerticalBlock c s d t) (verticalEntries (rayLinear ax c s d t))
    (verticalEntries (rayQuadratic ax c s d t)) hn (by
      intro q
      apply Matrix.IsSymm.ext
      intro i j
      simp only [blockPolynomial,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,verticalEntries,Matrix.of_apply]
      rw [rayLinear_symmetric ax c s d t (iVert j) (iVert i),
        rayQuadratic_symmetric ax c s d t (iVert j) (iVert i)]
      exact congrArg (fun x => x+q*rayLinear ax c s d t (iVert i) (iVert j)+
        q^2*rayQuadratic ax c s d t (iVert i) (iVert j))
          (rayInitial_symmetric hc d t (iVert j) (iVert i)))

theorem liftedMixedEntry (L : Block) (H : TensorEntries) (i j : Fin 2) :
    (mixedEntries H+L*verticalEntries H) i j = realLiftRow L H i (iVert j) := by
  simp [mixedEntries,verticalEntries,realLiftRow,iVert,Matrix.mul_apply,Fin.sum_univ_two]
  ring

private theorem second_raw_entry (A V L : Block) (H K : TensorEntries) (symK : ∀ i j,K i j=K j i)
    (i j : Fin 2) :
    (A-shiftOffset (mixedEntries K) (verticalEntries K) L+
      (mixedEntries H+L*verticalEntries H)*V*(mixedEntries H+L*verticalEntries H)ᵀ) i j =
    K (iBase i) (iBase j)+A i j-
      (realLiftRow L K i (iBase j)+L j 0*realLiftRow L K i 2+L j 1*realLiftRow L K i 3)+
      realVerticalPair V (fun n=>realLiftRow L H i (iVert n)) (fun n=>realLiftRow L H j (iVert n)) := by
  simp only [shiftOffset,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.transpose_apply,mixedEntries,verticalEntries,Matrix.of_apply]
  simp only [realVerticalPair,realLiftRow,show iVert 0 = 2 from rfl,show iVert 1 = 3 from rfl]
  rw [symK 2 (iBase j),symK 3 (iBase j)]
  ring



private theorem third_matrix_entry (V D E C : Block) (hs : V.IsSymm) :
    (E*V*Dᵀ + D*V*Eᵀ - D*V*C*V*Dᵀ) 0 0 =
      2*realVerticalPair V (D 0) (E 0) - realVerticalPair C
        (fun i=> V i 0*D 0 0+V i 1*D 0 1) (fun i=>V i 0*D 0 0+V i 1*D 0 1) := by
  have h10 : V 1 0=V 0 1 := congrArg (fun M : Block=>M 0 1) hs.eq
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.transpose_apply,realVerticalPair,h10]
  ring

theorem chart_parameter_two (ax : Axis) {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ)
    (hn : IsUnit (rayVerticalBlock c s d t).det) (i j : Fin 4) :
    iteratedDeriv 2 (fun q => chartSchurMetric ax c s d t q i j) 0 / 2 =
      rayAssembledTwo ax c s d i j t := by
  by_cases hi : i.val<2 <;> by_cases hj : j.val<2
  · let a : Fin 2 := ⟨i.val,hi⟩
    let b : Fin 2 := ⟨j.val,hj⟩
    have he := congrArg (fun M : Block => M a b) (upper_coeff ax hc d t hn).2.1
    have htwo : ((2:ℕ).factorial : ℝ)=2 := by norm_num
    simp only [coeff,Matrix.of_apply,htwo] at he
    simp only [chartSchurMetric,hi,hj,↓reduceDIte]
    refine he.trans ?_
    have ht := second_raw_entry (baseQuadratic c s d t) (rayVerticalBlock c s d t)⁻¹
      (rayShift c s d t) (rayLinear ax c s d t) (rayQuadratic ax c s d t)
      (rayQuadratic_symmetric ax c s d t) a b
    simpa only [rayAssembledTwo,hi,hj,↓reduceDIte] using ht
  all_goals
    simp only [chartSchurMetric,rayAssembledTwo,hi,hj,↓reduceDIte]
    have he := polynomial_coeff (rayInitial c s d t i j) (rayLinear ax c s d t i j) (rayQuadratic ax c s d t i j) 0 (2 : Fin 4)
    simpa only [mul_zero,add_zero,show (((2:Fin 4).val.factorial:ℕ):ℝ)=2 from by norm_num] using he

theorem chart_parameter_three00 (ax : Axis) {c s : ℝ} (hc : c^2+s^2=1) (t : ℝ)
    (hn : IsUnit (rayVerticalBlock c s (basisDir 2) t).det) :
    iteratedDeriv 3 (fun q => chartSchurMetric ax c s (basisDir 2) t q 0 0) 0 / 6 =
      rayAssembledThree00 ax c s t := by
  let d := basisDir 2
  let V := (rayVerticalBlock c s d t)⁻¹
  let L := rayShift c s d t
  let H := rayLinear ax c s d t
  let K := rayQuadratic ax c s d t
  let D := mixedEntries H+L*verticalEntries H
  let E := mixedEntries K+L*verticalEntries K
  have hs : (rayVerticalBlock c s d t).IsSymm :=
    Matrix.IsSymm.ext fun i j => rayInitial_symmetric hc d t (iVert j) (iVert i)
  have hv : V.IsSymm := by change (rayVerticalBlock c s d t)⁻¹ᵀ = _; rw [Matrix.transpose_nonsing_inv,hs.eq]
  have he := congrArg (fun M : Block => M 0 0) (upper_coeff ax hc d t hn).2.2
  have hthree : ((3:ℕ).factorial : ℝ)=6 := by norm_num
  simp only [coeff,Matrix.of_apply,hthree] at he
  apply he.trans
  have e := third_matrix_entry V D E (verticalEntries H) hv
  have rowD : D 0 = fun n=>realLiftRow L H 0 (iVert n) := funext (liftedMixedEntry L H 0)
  have rowE : E 0 = fun n=>realLiftRow L K 0 (iVert n) := funext (liftedMixedEntry L K 0)
  rw [rowD,rowE] at e
  exact e

theorem rayVertical_eventually_unit {c s z : ℝ} (h : GenericAngle c s z) (d : Vec) :
    ∀ᶠ t in 𝓝 (0:ℝ), IsUnit (rayVerticalBlock c s d t).det := by
  let C : JetBlock := fun i j => metricJet c s d (iVert i) (iVert j)
  have hden : 4-c*c ≠ 0 := by nlinarith [h.cos_sq,h.pos]
  have hC : HasBlockJet (rayVerticalBlock c s d) C :=
    fun i j => metricJet_correct hden d (iVert i) (iVert j)
  have hJ : jetProd (verticalInverse c s d) C = jetId := funext fun i=>funext fun j=>verticalProduct_eq h d i j
  exact (hC.eventually_invertible hJ).mono fun _ hx=>isUnit_iff_ne_zero.mpr hx

/-- The full second parameter coefficient of the nonlinear Schur metric on
every normalized coordinate ray has the spatial jet used by the certificate. -/
theorem assembledSecond_derivatives {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis)
    (d : Vec) (i j : Fin 4) :
    HasJet (fun t=>iteratedDeriv 2 (fun q=>chartSchurMetric ax c s d t q i j) 0/2)
      (assembledSecond ax c s d i j) :=
  (assembledSecond_correct h ax d i j).congr_germ ((rayVertical_eventually_unit h d).mono fun t ht=>
    (chart_parameter_two ax (by linarith [h.sin_sq,h.cos_sq]) d t ht i j).symm)

/-- The cubic unshifted (00) coordinate coefficient has the spatial jet
used in the third-order principal curvature term. -/
theorem thirdUpper00_derivatives {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    HasJet (fun t=>iteratedDeriv 3 (fun q=>chartSchurMetric ax c s (basisDir 2) t q 0 0) 0/6)
      (thirdUpper00 ax c s) :=
  (thirdUpper00_correct h ax).congr_germ ((rayVertical_eventually_unit h (basisDir 2)).mono fun t ht=>
    (chart_parameter_three00 ax (by linarith [h.sin_sq,h.cos_sq]) t ht).symm)

end Petersen.Certificate.BackgroundJets
