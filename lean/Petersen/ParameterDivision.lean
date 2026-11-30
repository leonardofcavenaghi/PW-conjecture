import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Smooth division by the deformation parameter

If a smooth reduced value and its first parameter derivative vanish on the
initial slice, its quotient by the square of the parameter extends smoothly
in both the parameter and the base point.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff Interval
namespace Petersen

universe u
variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

private def integralPartial (F : P × ℝ → W) (q : P × ℝ) : P →L[ℝ] W :=
  (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ P ℝ)

omit [ProperSpace P] [CompleteSpace W] in
private theorem integralPartial_smooth {F : P × ℝ → W} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (integralPartial F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

omit [CompleteSpace W] in
private theorem parameterIntegral_derivative {F : P × ℝ → W} (hF : ContDiff ℝ ∞ F) (p : P) :
    HasFDerivAt (fun x => ∫ t in 0..1, F (x,t))
      (∫ t in 0..1, integralPartial F (p,t)) p := by
  have hG := (integralPartial_smooth hF).continuous
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod (isCompact_Icc (α := ℝ) (a := 0) (b := 1))).bddAbove_image
    (f := fun q => ‖integralPartial F q‖) hG.norm.continuousOn
  have hc (x : P) : Continuous (fun t => F (x,t)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x t => F (x,t)) (F' := fun x t => integralPartial F (x,t))
    (μ := volume) (bound := fun _ => C) (closedBall_mem_nhds p zero_lt_one)
    (.of_forall fun x => (hc x).aestronglyMeasurable) ((hc p).intervalIntegrable _ _)
    ((hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun t ht x hx => hC ⟨(x,t),⟨hx,by simpa [uIoc_of_le zero_le_one] using Ioc_subset_Icc_self ht⟩,rfl⟩)
    intervalIntegrable_const
  exact .of_forall fun t _ x _ =>
    (hF.differentiable (by simp) (x,t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)

/-- Smooth dependence of a compact interval integral on a finite-dimensional
parameter, including when the integrand takes values in a Banach space. -/
theorem contDiff_parameterIntegral {F : P × ℝ → W} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x => ∫ t in 0..1, F (x,t)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing W with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (parameterIntegral_derivative hF x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (parameterIntegral_derivative hF x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x => ∫ t in 0..1, F (x,t)) =
      (fun x => ∫ t in 0..1, integralPartial F (x,t)) from
      funext fun x => (parameterIntegral_derivative hF x).fderiv]
    exact ih (integralPartial_smooth hF)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]

/-- Parameter derivative with the point on the zero locus held fixed. -/
def parameterDerivative (m : ℝ × Y → ℝ) (q : ℝ × Y) : ℝ := fderiv ℝ m q (1,0)

omit [ProperSpace Y] in
theorem parameterDerivative_smooth {m : ℝ × Y → ℝ} (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (parameterDerivative m) :=
  (hm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_parameter_division {m : ℝ × Y → ℝ} (hm : ContDiff ℝ ∞ m) :
    ∃ h : ℝ × Y → ℝ, ContDiff ℝ ∞ h ∧
      (∀ s y, m (s,y) - m (0,y) = s * h (s,y)) ∧
      ∀ y, h (0,y) = parameterDerivative m (0,y) := by
  let D := parameterDerivative m
  have hD : ContDiff ℝ ∞ D := parameterDerivative_smooth hm
  let h := fun q : ℝ × Y => ∫ t in 0..1, D (t*q.1,q.2)
  refine ⟨h,contDiff_parameterIntegral (hD.comp ((contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd)),?_,?_⟩
  · intro s y
    have hd (t : ℝ) : HasDerivAt (fun t => m (t*s,y)) (D (t*s,y)*s) t := by
      have h₁ := ((hm.differentiable (by simp) (t*s,y)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).mul_const s).prodMk (hasDerivAt_const t y)))
      convert h₁ using 1
      change fderiv ℝ m (t*s,y) (1,0) * s = _
      rw [mul_comm, ← smul_eq_mul, ← map_smul]
      simp
    have hc : Continuous (fun t : ℝ => D (t*s,y)*s) :=
      (hD.continuous.comp ((continuous_id.mul continuous_const).prodMk continuous_const)).mul continuous_const
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ => hd t) (hc.intervalIntegrable 0 1)
    simpa [h, intervalIntegral.integral_mul_const,mul_comm s] using he.symm
  · intro y
    simp [h,D]

theorem smooth_parameter_square_division {m : ℝ × Y → ℝ} (hm : ContDiff ℝ ∞ m)
    (h₀ : ∀ y, m (0,y) = 0) (h₁ : ∀ y, parameterDerivative m (0,y) = 0) :
    ∃ H : ℝ × Y → ℝ, ContDiff ℝ ∞ H ∧ ∀ s y, m (s,y) = s^2 * H (s,y) := by
  obtain ⟨h,hh,he,hinit⟩ := smooth_parameter_division hm
  obtain ⟨H,hH,hE,_⟩ := smooth_parameter_division hh
  refine ⟨H,hH,fun s y => ?_⟩
  have hd := he s y
  have hd' := hE s y
  rw [h₀,sub_zero] at hd
  rw [hinit,h₁,sub_zero] at hd'
  rw [hd,hd']
  ring

end Petersen
