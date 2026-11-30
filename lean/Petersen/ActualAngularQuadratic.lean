import Petersen.AngularGraphMinimum
import Petersen.AngularCorrectionDifference
import Petersen.EvenTorusMetric

/-! # Decomposing the actual quadratic value into its linear-metric test and its second tensor -/

noncomputable section
open Filter Topology Matrix Manifold
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularVariation AngularChart FlatCoordinates Background Perturbation MetricFamily
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100
local notation "T" => Background.Total

def rawMetric (G H : MetricField) : Family := fun z => G z.2 + z.1 • H z.2

theorem rawMetric_smooth {G H : MetricField} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (rawMetric G H) :=
  (hG.comp contDiff_snd).add (contDiff_fst.smul (hH.comp contDiff_snd))

@[simp] theorem rawMetric_zero (G H : MetricField) : slice (rawMetric G H) 0 = tensor G := by
  funext x a b; simp [rawMetric,slice,tensor]

theorem rawMetric_first {G H : MetricField} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) :
    slice (timeD (rawMetric G H)) 0 = tensor H := by
  funext x U W
  have hd := ((Expression.entry U W).parameter_deriv (rawMetric_smooth hG hH) 0 x).deriv
  change deriv (fun s : ℝ => G x U W+s*H x U W) 0 = _ at hd
  exact hd.symm.trans (by simp [tensor])

theorem rawMetric_second {G H : MetricField} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (U W : Angle) :
    angularCoefficient (rawMetric G H) 0 angleInclude U W = 0 := by
  funext q
  let x := angleInclude q
  let a := G x (angleInclude U) (angleInclude W)
  let b := H x (angleInclude U) (angleInclude W)
  have hd := (Expression.entry (angleInclude U) (angleInclude W)).parameter_second (rawMetric_smooth hG hH) 0 x
  change iteratedDeriv 2 (fun s : ℝ => a+s*b) 0=_ at hd
  have h := polynomial_coeff a b 0 0 (2:Fin 4)
  change iteratedDeriv 2 (fun s => a+s*b+s^2*0+s^3*0) 0/↑(2:ℕ).factorial=(0:ℝ) at h
  simp only [mul_zero,add_zero,Nat.factorial_two,Nat.cast_ofNat,hd] at h
  simpa only [angularCoefficient,zero_add] using h

theorem ChartRealizes.first_field {P : T} {b : Vec} {hp : Equatorial P b} {t : ℝ} {ht : 0<t} {a : Amplitudes}
    {f : Petersen.Total → CorrectionValues} {G : Family} (hG : ChartRealizes hp ht a f G) (hf : SmoothCorrections f) (hs : ContDiff ℝ ∞ G) :
    slice (timeD G) 0 = tensor (firstField P b ht a) := by
  funext x u v
  let p := sphereParam hp x
  let A := mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) x
  have he : (fun s => G (s,x) u v) =ᶠ[𝓝 0] fun s => assembled ht a f s p (A u) (A v) := hG.mono fun _ h => h x u v
  have hd := ((Expression.entry u v).parameter_deriv hs 0 x).deriv
  simp only [Expression.spatial,slice] at hd
  change timeD G (0,x) u v = first (param P b x) ht a (fderiv ℝ (param P b) x u) (fderiv ℝ (param P b) x v)
  rw [←hd,he.deriv_eq,assembled_first ht a f hf]
  dsimp only [p,A]; rw [sphereParam_ambient,sphereParam_differential,sphereParam_differential]

/-- The angular restriction of the geometric, Schur-completed second metric coefficient. -/
def secondAngular {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (a : Amplitudes)
    (f : Petersen.Total → CorrectionValues) (U W q : Angle) :=
  let x := angleInclude q
  let D := mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) x
  iteratedDeriv 2 (fun s => assembled ht a f s (sphereParam hp x) (D (angleInclude U)) (D (angleInclude W))) 0/2

theorem ChartRealizes.second_field {P : T} {b : Vec} {hp : Equatorial P b} {t : ℝ} {ht : 0<t} {a : Amplitudes}
    {f : Petersen.Total → CorrectionValues} {G : Family} (hG : ChartRealizes hp ht a f G) (hs : ContDiff ℝ ∞ G) (U W : Angle) :
    angularCoefficient G 0 angleInclude U W = secondAngular hp ht a f U W := by
  funext q; let x := angleInclude q
  let D := mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) x
  have he : (fun s => G (s,x) (angleInclude U) (angleInclude W)) =ᶠ[𝓝 0]
      fun s => assembled ht a f s (sphereParam hp x) (D (angleInclude U)) (D (angleInclude W)) := hG.mono fun _ h => h x _ _
  have hd := (Expression.entry (angleInclude U) (angleInclude W)).parameter_second hs 0 x
  simp only [Expression.spatial,slice] at hd
  simp only [angularCoefficient,zero_add,secondAngular]
  exact congrArg (·/2) (hd.symm.trans (he.iteratedDeriv_eq 2))

/-- For every original amplitude ray and correction field, the second jet
of the true graph minimum is the raw first-tensor contribution plus the
linear angular curvature of the completed second tensor. -/
theorem actual_quadratic_decomposition {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (hgen : (P.1 ⬝ᵥ P.2)^2 < 1)
    {a : Amplitudes} {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) {G : Family}
    (hG : ChartRealizes hp ht a f G) (hs : ContDiff ℝ ∞ G) {r : ℝ} (hr : 0<r) :
    iteratedDeriv 2 (longitudeMinimum G r) 0/2 =
      iteratedDeriv 2 (longitudeMinimum (rawMetric (metricField P b t) (firstField P b ht a)) r) 0/2 +
      operator (secondAngular hp ht a f X X) (secondAngular hp ht a f Y Y) (secondAngular hp ht a f X Y) 0 := by
  let h₀ := metricField_smooth P b ht
  let h₁ := firstField_smooth P b ht a
  have h := longitude_minimum_compare hp ht hgen hs (rawMetric_smooth h₀ h₁) hG.background (rawMetric_zero _ _)
    ((hG.first_field hf hs).trans (rawMetric_first h₀ h₁).symm) hr
  simp only [rawMetric_second h₀ h₁,sub_zero,hG.second_field hs] at h
  linarith only [h]

end Petersen.GaugeComparison
