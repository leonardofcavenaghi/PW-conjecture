import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # The moving minimum in Section 4

The parameter space may include both the point on the zero locus and the
deformation parameter. The normal coordinates lie in a finite-dimensional
normed space. A strict minimum with invertible normal Hessian persists as
a smooth minimum on a fixed normal ball.
-/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace Petersen

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def normalDifferential (u : P × V → ℝ) (p : P × V) : V →L[ℝ] ℝ :=
  (fderiv ℝ u p).comp (ContinuousLinearMap.inr ℝ P V)

def normalHessian (u : P × V → ℝ) (p : P × V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (fderiv ℝ (normalDifferential u) p).comp (ContinuousLinearMap.inr ℝ P V)

omit [CompleteSpace P] [CompleteSpace V] in
theorem normalDifferential_eq {u : P × V → ℝ} (hu : ContDiff ℝ ∞ u) (p : P) (z : V) :
    normalDifferential u (p,z) = fderiv ℝ (fun w => u (p,w)) z :=
  (((hu.differentiable (by simp) (p,z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right p z)).fderiv).symm

/-- Existence of a smooth stationary graph. Its first derivative is the
negative inverse normal Hessian applied to the mixed derivative. -/
theorem stationary_graph {u : P × V → ℝ} (hu : ContDiff ℝ ∞ u) (p : P)
    (h₀ : normalDifferential u (p,0) = 0) (hH : (normalHessian u (p,0)).IsInvertible) :
    ∃ φ : P → V, φ p = 0 ∧ ContDiffAt ℝ ∞ φ p ∧
      HasFDerivAt φ (-(normalHessian u (p,0)).inverse ∘L
        (fderiv ℝ (normalDifferential u) (p,0) ∘L ContinuousLinearMap.inl ℝ P V)) p ∧
      (∀ᶠ q in 𝓝 (p,(0 : V)), normalDifferential u q = 0 ↔ φ q.1 = q.2) := by
  have hd : ContDiffAt ℝ ∞ (normalDifferential u) (p,0) :=
    (hu.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hd.implicitFunction hn hH, hd.implicitFunction_apply_self hn hH,
    hd.contDiffAt_implicitFunction hn hH, (hd.hasStrictFDerivAt_implicitFunction hn hH).hasFDerivAt, ?_⟩
  simpa only [h₀] using hd.eventually_apply_eq_iff_implicitFunction hn hH

/-- A compact normal sphere separates the minimizer from the boundary of
a fixed ball for every nearby parameter. This identifies the stationary
graph with the actual infimum used in the reduced expansion. -/
theorem smooth_normal_minimum [ProperSpace V] {u : P × V → ℝ} (hu : ContDiff ℝ ∞ u) (p : P)
    (hstrict : ∀ᶠ z in 𝓝 (0 : V), z ≠ 0 → u (p,0) < u (p,z))
    (hH : (normalHessian u (p,0)).IsInvertible) :
    ∃ (φ : P → V) (r : ℝ), 0 < r ∧ φ p = 0 ∧ ContDiffAt ℝ ∞ φ p ∧
      ∀ᶠ a in 𝓝 p, φ a ∈ ball 0 r ∧ IsMinOn (fun z => u (a,z)) (closedBall 0 r) (φ a) := by
  have hmin : IsLocalMin (fun z => u (p,z)) 0 := by
    filter_upwards [hstrict] with z hz
    rcases eq_or_ne z 0 with rfl | hn
    · exact le_rfl
    · exact (hz hn).le
  have h₀ : normalDifferential u (p,0) = 0 := (normalDifferential_eq hu _ _).trans hmin.fderiv_eq_zero
  obtain ⟨φ,hφ,hsmooth,_,hgraph⟩ := stationary_graph hu p h₀ hH
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hgraph
  obtain ⟨r,hr,hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hW hstrict)
  refine ⟨φ,r,hr,hφ,hsmooth,?_⟩
  have hbound : ∀ᶠ a in 𝓝 p, ∀ w ∈ sphere (0 : V) r, u (a,0) < u (a,w) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro w hw
    have hn : w ≠ 0 := by rintro rfl; exact hr.ne (by simpa using hw)
    have hlt := (hrW (sphere_subset_closedBall hw)).2 hn
    exact (isOpen_lt (hu.continuous.comp (continuous_fst.prodMk continuous_const))
      hu.continuous).mem_nhds hlt
  filter_upwards [hbound, hU] with a hboundary ha
  have hz : (0 : V) ∈ closedBall 0 r := mem_closedBall_self hr.le
  have hc : Continuous (fun z => u (a,z)) := hu.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨w,hw,hm⟩ := (isCompact_closedBall (0:V) r).exists_isMinOn ⟨0,hz⟩ hc.continuousOn
  have hwi : w ∈ ball 0 r := lt_of_le_of_ne hw fun he =>
    (not_lt_of_ge (hm hz)) (hboundary w he)
  have hs : normalDifferential u (a,w) = 0 := (normalDifferential_eq hu _ _).trans
    (hm.isLocalMin (closedBall_mem_nhds_of_mem hwi)).fderiv_eq_zero
  have he : φ a = w := (hUW (Set.mk_mem_prod ha (hrW hw).1)).mp hs
  exact he.symm ▸ ⟨hwi,hm⟩

end Petersen
