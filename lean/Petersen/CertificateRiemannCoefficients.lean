import Petersen.CertificateRiemannRay

/-! # Taylor coefficients of the genuine chart curvature components -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Filter Topology Matrix RayDerivatives Jet₂
open scoped ContDiff Matrix

abbrev RegularRay (F : ℝ → ℝ) := ContDiffAt ℝ ∞ F 0

theorem coeffAt_add (m : ℕ) {F G : ℝ → ℝ} (hf : RegularRay F) (hg : RegularRay G) :
    coeffAt m (fun q=>F q+G q) = coeffAt m F+coeffAt m G := by
  simp only [coeffAt,iteratedDeriv_fun_add (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top)),add_div]

theorem coeffAt_sub (m : ℕ) {F G : ℝ → ℝ} (hf : RegularRay F) (hg : RegularRay G) :
    coeffAt m (fun q=>F q-G q) = coeffAt m F-coeffAt m G := by
  simp only [coeffAt,iteratedDeriv_fun_sub (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top)),sub_div]

theorem coeffAt_div (m : ℕ) (F : ℝ → ℝ) (a : ℝ) : coeffAt m (fun q=>F q/a) = coeffAt m F/a := by
  simp only [coeffAt,div_eq_mul_inv,iteratedDeriv_mul_const_field]
  ring

theorem coeffAt_mul (n : ℕ) {F G : ℝ → ℝ} (hf : RegularRay F) (hg : RegularRay G) :
    coeffAt n (fun q=>F q*G q) = ∑ a ∈ Finset.antidiagonal n, coeffAt a.1 F * coeffAt a.2 G := by
  let f : smoothAtZero := ⟨F,hf⟩
  let g : smoothAtZero := ⟨G,hg⟩
  have h := congrArg (PowerSeries.coeff n) (taylor.map_mul f g)
  simp only [PowerSeries.coeff_mul,taylor_coeff] at h
  exact h

theorem coeffAt_sum {ι : Type*} (n : ℕ) (S : Finset ι) {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ S, RegularRay (F i)) :
    coeffAt n (fun q=>∑ i ∈ S,F i q) = ∑ i ∈ S, coeffAt n (F i) := by
  simp only [coeffAt,← Finset.sum_div]
  exact congrArg (·/(n.factorial : ℝ)) (iteratedDeriv_fun_sum (n:=n) (I:=S) (f:=F)
    (fun i hi=>(h i hi).of_le (by exact_mod_cast le_top)))

@[simp] theorem coeffAt_zero (F : ℝ → ℝ) : coeffAt 0 F=F 0 := by simp [coeffAt]
@[simp] theorem coeffAt_one (F : ℝ → ℝ) : coeffAt 1 F=deriv F 0 := by simp [coeffAt]

/-- The normalized deformation and ray coefficients commute even though the
Schur denominator need only be invertible in a neighborhood of the center. -/
theorem coeffAt_spatial {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (d : Vec) (i j : Fin 4) (m n : ℕ) :
    coeffAt m (spatialCoeff ax c s d i j n) =
      coeffAt n (fun t=>coeffAt m (fun q=>chartSchurMetric ax c s d t q i j)) := by
  have he := mixed_derivatives (chartSchurMetric_joint h ax d i j) n m
  change coeffAt m (fun q=>coeffAt n (fun t=>chartSchurMetric ax c s d t q i j)) = _
  simp only [coeffAt,div_eq_mul_inv,iteratedDeriv_mul_const_field]
  rw [he]
  ring

/-- Input metric coefficients, in deformation order, for each of the three
spatial orders used by the Riemann formula. -/
def jetCoefficient (j : Jet₂) (n : Fin 3) := ![j.value,j.linear,j.quadratic] n

theorem HasJet.coeffAt {F : ℝ → ℝ} {J : Jet₂} (hj : HasJet F J) (n : Fin 3) :
    coeffAt n F = jetCoefficient J n := by
  obtain ⟨v,l,q⟩ := hj.derivatives
  fin_cases n
  · exact (coeffAt_zero _).trans v
  · exact (coeffAt_one _).trans l
  · simpa only [BackgroundJets.coeffAt,show ((2:ℕ).factorial:ℝ)=2 from by norm_num] using q

theorem spatial_coeff_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (d : Vec) (i j : Fin 4) (n : Fin 3) :
    coeffAt 0 (spatialCoeff ax c s d i j n) = jetCoefficient (metricJet c s d i j) n := by
  rw [coeffAt_spatial h]
  simpa only [coeffAt_zero] using (chart_zero h ax d i j).coeffAt n

theorem spatial_coeff_one {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (d : Vec) (i j : Fin 4) (n : Fin 3) :
    coeffAt 1 (spatialCoeff ax c s d i j n) = jetCoefficient (firstTensor ax.channel c s d i j) n := by
  rw [coeffAt_spatial h]
  simpa only [coeffAt_one] using (chart_first h ax d i j).coeffAt n

theorem spatial_coeff_two {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (d : Vec) (i j : Fin 4) (n : Fin 3) :
    coeffAt 2 (spatialCoeff ax c s d i j n) = jetCoefficient (assembledSecond ax c s d i j) n := by
  rw [coeffAt_spatial h]
  exact (assembledSecond_derivatives h ax d i j).coeffAt n

theorem gamma_coeff (m : ℕ) {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k : Fin 4) :
    coeffAt m (fun q=>rayGamma ax c s q i j k) =
      (coeffAt m (spatialCoeff ax c s (basisDir i) j k 1)+coeffAt m (spatialCoeff ax c s (basisDir j) i k 1)-
        coeffAt m (spatialCoeff ax c s (basisDir k) i j 1))/2 := by
  let hs := spatialCoeff_smooth h ax
  simp only [rayGamma,coeffAt_div,coeffAt_sub m ((hs _ _ _ 1).add (hs _ _ _ 1)) (hs _ _ _ 1),
    coeffAt_add m (hs _ _ _ 1) (hs _ _ _ 1)]

theorem gamma_coeff_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k : Fin 4) :
    coeffAt 0 (fun q=>rayGamma ax c s q i j k) = gamma c s i j k := by
  rw [gamma_coeff 0 h]
  simp only [show ∀ d i j, coeffAt 0 (spatialCoeff ax c s d i j 1) = (metricJet c s d i j).linear from
    fun d i j=>spatial_coeff_zero h ax d i j 1]
  rfl

theorem gamma_coeff_one {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k : Fin 4) :
    coeffAt 1 (fun q=>rayGamma ax c s q i j k) = firstGamma ax.channel c s i j k := by
  rw [gamma_coeff 1 h]
  simp only [show ∀ d i j, coeffAt 1 (spatialCoeff ax c s d i j 1) = (firstTensor ax.channel c s d i j).linear from
    fun d i j=>spatial_coeff_one h ax d i j 1]
  rfl

theorem gamma_coeff_two {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k : Fin 4) :
    coeffAt 2 (fun q=>rayGamma ax c s q i j k) = gammaSecond ax c s i j k := by
  rw [gamma_coeff 2 h]
  simp only [show ∀ d i j, coeffAt 2 (spatialCoeff ax c s d i j 1) = (assembledSecond ax c s d i j).linear from
    fun d i j=>spatial_coeff_two h ax d i j 1]
  rfl

end Petersen.Certificate.BackgroundJets
