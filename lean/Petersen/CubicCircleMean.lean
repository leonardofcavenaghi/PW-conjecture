import Petersen.CubicPolarization
import Petersen.CoefficientIntegrals

/-! # Four samples determine the full angular mean of a cubic -/

noncomputable section
namespace Petersen.CubicSelection
open Real Coefficients MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem four_sum (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v w : E) (a b : ℝ) :
    let P := shiftedCubic T u v w
    P a b + P (-b) a + P (-a) (-b) + P b (-a) =
      4*T u u u + 2*(a^2+b^2)*(mixedCoefficient T u v + mixedCoefficient T u w) := by
  simp only [shiftedCubic,mixedCoefficient,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

private theorem series_mean_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    angularMean (fun x => f x + g x) = angularMean f + angularMean g := by
  rw [angularMean,angularMean,angularMean,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  ring

/-- A cubic restricted to an affine circle has degree at most three in the
sine and cosine. Its mean equals the mean of its values at four quarter turns. -/
theorem cubic_circle_mean (T : E [×3]→L[ℝ] ℝ) (u v w : E) :
    let F := fun θ : ℝ => T (fun _ => u + cos θ • v + sin θ • w)
    angularMean F = (F 0 + F (π/2) + F π + F (-(π/2)))/4 := by
  let F := fun θ : ℝ => T (fun _ => u + cos θ • v + sin θ • w)
  change angularMean F = _
  have hc : Continuous F := T.cont.comp (continuous_pi fun _ =>
    (continuous_const.add (continuous_cos.smul continuous_const)).add (continuous_sin.smul continuous_const))
  have hp : Function.Periodic F (2*π) := fun x => by simp [F]
  let Q := shiftedCubic (trilinear T) u v w
  have hF (x : ℝ) : F x = Q (cos x) (sin x) := (trilinear_diag T _).symm
  let S := fun x : ℝ => F x + F (x+π/2) + F (x+π) + F (x+(-(π/2)))
  have he (x : ℝ) : S x = F 0 + F (π/2) + F π + F (-(π/2)) := by
    have hh (a b : ℝ) (h : a^2+b^2=1) : Q a b + Q (-b) a + Q (-a) (-b) + Q b (-a) =
        4*trilinear T u u u + 2*(mixedCoefficient (trilinear T) u v + mixedCoefficient (trilinear T) u w) := by
      rw [show Q a b + Q (-b) a + Q (-a) (-b) + Q b (-a)=_ from four_sum _ u v w a b,h,mul_one]
    have hx := (hh (cos x) (sin x) (by linarith only [sin_sq_add_cos_sq x])).trans (hh 1 0 (by norm_num)).symm
    simpa [S,hF,Real.cos_add,Real.sin_add] using hx
  have hshift (t : ℝ) : Continuous (fun x => F (x+t)) := hc.comp (continuous_id.add continuous_const)
  have h₁ : angularMean S = angularMean F + angularMean F + angularMean F + angularMean F := by
    let f (a : ℝ) := fun x => F (x+a)
    have add {g k : ℝ → ℝ} (hg : Continuous g) (hk : Continuous k) :
        angularMean (g+k)=angularMean g + angularMean k := series_mean_add hg hk
    change angularMean (F + f (π/2) + f π + f (-(π/2)))=_
    rw [add ((hc.add (hshift (π/2))).add (hshift π)) (hshift (-(π/2))),
      add (hc.add (hshift (π/2))) (hshift π),add hc (hshift _)]
    simp only [angularMean_shift hp]
  have h₂ : angularMean S = F 0 + F (π/2) + F π + F (-(π/2)) := by
    rw [funext he,angularMean,intervalIntegral.integral_const]
    simp [smul_eq_mul,Real.pi_ne_zero]
  change angularMean F = (F 0 + F (π/2) + F π + F (-(π/2)))/4
  linarith

end Petersen.CubicSelection
