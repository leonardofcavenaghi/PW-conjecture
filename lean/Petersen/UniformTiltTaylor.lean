import Petersen.NormalMinimum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniform quadratic control near the zero section of a smooth family -/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace Petersen

/-- On a compact set of base parameters, a smooth scalar vanishing to first
order on the zero section is bounded by a constant times squared normal
distance on any fixed ball. -/
theorem uniform_normal_quadratic {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    {K : Set P} (hK : IsCompact K) {R : ℝ} (hR : 0≤R)
    {u : P × V → ℝ} (hu : ContDiff ℝ ∞ u) (hz : ∀ p∈K,u (p,0)=0)
    (hgrad : ∀ p∈K,normalDifferential u (p,0)=0) :
    ∃ C : ℝ, 0≤C ∧ ∀ p∈K, ∀ z : V, ‖z‖≤R → |u (p,z)|≤C*‖z‖^2 := by
  let D := normalDifferential u
  let H := normalHessian u
  have hd : ContDiff ℝ ∞ D := (hu.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const
  have hh : Continuous H := ((hd.fderiv_right (m:=∞) (by simp)).clm_comp contDiff_const).continuous
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall (0:V) R)).bddAbove_image (Continuous.norm (E:=V →L[ℝ] V →L[ℝ] ℝ) (f:=H) hh).continuousOn
  let A := max C 0
  have hA : 0≤A := le_max_right _ _
  refine ⟨A,hA,?_⟩
  intro p hp z hzR
  have hD : ContDiff ℝ ∞ (fun w : V => D (p,w)) := hd.comp (contDiff_const.prodMk contDiff_id)
  have hH (w : V) : fderiv ℝ (fun w : V => D (p,w)) w=H (p,w) :=
    ((hd.differentiable (by simp) (p,w)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right p w)).fderiv
  have hDB (w : V) (hw : ‖w‖≤R) : ‖D (p,w)‖≤A*‖w‖ := by
    have h := (convex_closedBall (0:V) R).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hD.differentiable (by simp) x)
      (C:=A) (fun x hx => by rw [hH x]; exact (hC ⟨(p,x),⟨hp,hx⟩,rfl⟩).trans (le_max_left C 0))
      (mem_closedBall_self hR) (show w∈closedBall (0:V) R by simpa using hw)
    simpa only [D,hgrad p hp,sub_zero] using h
  have hs : ContDiff ℝ ∞ (fun w : V => u (p,w)) := hu.comp (contDiff_const.prodMk contDiff_id)
  have h := (convex_closedBall (0:V) ‖z‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hs.differentiable (by simp) x) (C:=A*‖z‖)
    (fun x hx => by
      rw [←normalDifferential_eq hu]
      have hx' : ‖x‖≤‖z‖ := by simpa using hx
      exact (hDB x (hx'.trans hzR)).trans (mul_le_mul_of_nonneg_left hx' hA))
    (mem_closedBall_self (norm_nonneg z)) (show z∈closedBall (0:V) ‖z‖ by simp)
  simpa only [hz p hp,sub_zero,Real.norm_eq_abs,pow_two,mul_assoc] using h

end Petersen
