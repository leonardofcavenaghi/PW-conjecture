import Petersen.CertificateRiemannPrincipal
import Petersen.ReducedJets

/-! # The third parameter coefficient of the angular principal curvature -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Filter Topology Jet₂ MetricFamily
open scoped ContDiff

private theorem sample_double (c s u v t : ℝ) :
    sample c s (u+u) (v+v) t = sample c s u v (2*t) := by
  simp only [sample,show ∀ w : ℝ, t*(w+w)=2*t*w from fun w=>by ring]

/-- The parameter on each of the normalized-coordinate rays scales linearly
with its displacement vector. This holds before taking any derivatives. -/
theorem chartSchurMetric_double (ax : Axis) (c s : ℝ) (d : Vec) (t q : ℝ) (i j : Fin 4) :
    chartSchurMetric ax c s (d+d) t q i j = chartSchurMetric ax c s d (2*t) q i j := by
  simp only [chartSchurMetric,rayInitial,rayLinear,rayQuadratic,raySecond,rayBaseTwo,
    baseConstant,baseLinear,baseQuadratic,rayPoint,rayColumn,realMetricRay,realFirstRay,
    mixedEntries,verticalEntries,Pi.add_apply,sample_double]

private theorem coeffAt_double {F : ℝ → ℝ} (h : ContDiffAt ℝ 2 F 0) :
    coeffAt 2 (fun t=>F (2*t)) = 4*coeffAt 2 F := by
  obtain ⟨G,hG,he⟩ := Petersen.curve_germ_extension (n:=2) h
  have hh : (fun t : ℝ=>G (2*t)) =ᶠ[𝓝 0] (fun t=>F (2*t)) :=
    he.comp_tendsto (by simpa only [Pi.mul_apply,mul_zero] using (continuousAt_const.mul continuousAt_id : ContinuousAt (fun t : ℝ=>(2:ℝ)*t) 0).tendsto)
  simp only [coeffAt,← hh.iteratedDeriv_eq,← he.iteratedDeriv_eq,iteratedDeriv_comp_const_mul hG]
  norm_num
  ring

private theorem cubic_lower (ax : Axis) (c s : ℝ) (d : Vec) (t : ℝ) (i j : Fin 4)
    (hv : ¬ (i.val<2 ∧ j.val<2)) :
    coeffAt 3 (fun q=>chartSchurMetric ax c s d t q i j)=0 := by
  have he := polynomial_coeff (rayInitial c s d t i j) (rayLinear ax c s d t i j)
    (rayQuadratic ax c s d t i j) 0 (3 : Fin 4)
  by_cases hi : i.val<2 <;> by_cases hj : j.val<2
  · exact False.elim (hv ⟨hi,hj⟩)
  all_goals simpa only [coeffAt,chartSchurMetric,hi,hj,↓reduceDIte,mul_zero,add_zero] using he

theorem principal_coeff_three_raw {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    coeffAt 3 (fun q=>rayPrincipal ax c s q 0 2 0 2) = -(thirdUpper00 ax c s).quadratic := by
  let F (t : ℝ) := coeffAt 3 (fun q=>chartSchurMetric ax c s (basisDir 2) t q 0 0)
  have hF : HasJet F (thirdUpper00 ax c s) := thirdUpper00_derivatives h ax
  have hv (d i j) (hh : ¬(i.val<2 ∧ j.val<2)) : coeffAt 3 (spatialCoeff ax c s d i j 2)=0 := by
    rw [coeffAt_spatial h]
    simp_rw [fun t=>cubic_lower ax c s d t i j hh]
    simp [coeffAt]
  have h1 : coeffAt 3 (spatialCoeff ax c s (basisDir 2) 0 0 2) = (thirdUpper00 ax c s).quadratic := by
    rw [coeffAt_spatial h]
    exact hF.coeffAt 2
  have h2 : coeffAt 3 (spatialCoeff ax c s (basisDir 2+basisDir 2) 0 0 2)=4*(thirdUpper00 ax c s).quadratic := by
    rw [coeffAt_spatial h]
    simp only [chartSchurMetric_double]
    change coeffAt 2 (fun t=>F (2*t)) = _
    rw [coeffAt_double (hF.smoothAt.of_le (by decide)),show coeffAt 2 F=(thirdUpper00 ax c s).quadratic from hF.coeffAt 2]
  simp only [coeff_principal 3 h,coeff_DD 3 h,hv _ 0 2 (by decide),hv _ 2 0 (by decide),
    hv _ 2 2 (by decide),h1,h2]
  ring

end Petersen.Certificate.BackgroundJets
