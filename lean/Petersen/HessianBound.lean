import Petersen.NormalMinimum
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Normal Hessians from quadratic curvature estimates (Lemma 2.2)

A lower bound along every straight transverse line implies that the normal
Hessian is positive definite. Finite dimensionality turns this into the
invertibility used by the stationary graph theorem.
-/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen

theorem local_min_deriv₂ {g : ℝ → ℝ} (hm : IsLocalMin g 0) (hc : ContinuousAt g 0) :
    0 ≤ deriv (deriv g) 0 := by
  by_contra! hn
  have hM := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 0] (fun _ => g 0) :=
    (hm.and hM).mono fun _ h => le_antisymm h.2 h.1
  have hd := he.deriv.deriv_eq
  simp only [deriv_const',deriv_const] at hd
  linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A quadratic lower bound on a line gives a lower bound on the normal
second derivative on its direction. The function is only required to be
smooth near the origin. -/
theorem hessian_bound_on_line {f : V → ℝ} (hf : ContDiffAt ℝ 2 f 0) (v : V) (c : ℝ)
    (hb : ∀ᶠ s in 𝓝 (0:ℝ), c*s^2 ≤ f (s • v) - f 0) :
    2*c ≤ fderiv ℝ (fderiv ℝ f) 0 v v := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  let F := f ∘ L
  let g := fun s : ℝ => F s - c*s^2
  have hF : ContDiffAt ℝ 2 F 0 := (by simpa only [map_zero] using hf : ContDiffAt ℝ 2 f (L 0)).comp 0 L.contDiff.contDiffAt
  have hmin : IsLocalMin g 0 := by
    filter_upwards [hb] with s hs
    change f ((0:ℝ) • v) - c*0^2 ≤ f (s • v)-c*s^2
    simpa only [zero_smul,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] using (by linarith only [hs] : f (0:V)-c*0^2 ≤ f (s • v)-c*s^2)
  have h₂ := local_min_deriv₂ hmin (hF.continuousAt.sub (continuousAt_const.mul (continuousAt_id.pow 2)))
  have hpoly : ContDiff ℝ 2 (fun s : ℝ => c*s^2) := contDiff_const.mul (contDiff_id.pow 2)
  have hsub := iteratedDeriv_fun_sub hF hpoly.contDiffAt
  have he : iteratedDeriv 2 (fun s : ℝ => c*s^2) 0 = 2*c := by
    rw [iteratedDeriv_const_mul c (by fun_prop : ContDiffAt ℝ 2 (fun s : ℝ => s^2) 0)]
    norm_num [iteratedDeriv_fun_pow_zero,mul_comm]
  have hmid : 2*c ≤ iteratedDeriv 2 F 0 := by
    change 0 ≤ deriv (deriv (fun s : ℝ => F s-c*s^2)) 0 at h₂
    have hid (k : ℝ → ℝ) : iteratedDeriv 2 k 0 = deriv (deriv k) 0 := by
      simp [iteratedDeriv_succ]
    rw [← hid,hsub,he] at h₂
    linarith only [h₂]
  have hd : deriv F =ᶠ[𝓝 0] fun s => fderiv ℝ f (L s) v := by
    have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [ht (hf.eventually (by decide))] with s hs
    change ContDiffAt ℝ 2 f (L s) at hs
    have h := (hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).smul_const v)
    simpa only [one_smul] using h.deriv
  have hfd := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hfdL : DifferentiableAt ℝ (fderiv ℝ f) (L 0) := by simpa using hfd
  have hD := ((hfdL.hasFDerivAt.clm_apply (hasFDerivAt_const v (L 0))).comp_hasDerivAt 0
    (show HasDerivAt L v 0 by simpa [L] using ((hasDerivAt_id' (0:ℝ)).smul_const v)))
  rw [show iteratedDeriv 2 F 0 = deriv (deriv F) 0 by simp [iteratedDeriv_succ],hd.deriv_eq] at hmid
  exact hmid.trans_eq (hD.deriv.trans (by simp))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem normalHessian_eq_slice {u : P × V → ℝ} (hu : ContDiff ℝ ∞ u) (p : P) (z : V) :
    normalHessian u (p,z) = fderiv ℝ (fderiv ℝ (fun w => u (p,w))) z := by
  have hN : ContDiff ℝ ∞ (normalDifferential u) :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  have hd := ((hN.differentiable (by simp) (p,z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right p z)).fderiv
  have h : (normalDifferential u ∘ Prod.mk p) = fderiv ℝ (fun w => u (p,w)) :=
    funext fun w => normalDifferential_eq hu _ _
  rw [h] at hd
  exact hd.symm

/-- Strict quadratic growth along every normal direction supplies an
invertible normal Hessian. The constants may depend on the direction. -/
theorem normalHessian_invertible_of_growth [FiniteDimensional ℝ V] {u : P × V → ℝ}
    (hu : ContDiff ℝ ∞ u) (p : P)
    (hpos : ∀ v : V, v ≠ 0 → ∃ c > 0, ∀ᶠ s in 𝓝 (0:ℝ),
      c*s^2 ≤ u (p,s • v)-u (p,0)) : (normalHessian u (p,0)).IsInvertible := by
  let H := normalHessian u (p,0)
  have hf : ContDiff ℝ ∞ (fun z => u (p,z)) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hi : Function.Injective H := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra h
    obtain ⟨c,hc,hb⟩ := hpos v h
    have h₂ := hessian_bound_on_line (hf.contDiffAt.of_le (by decide)) v c hb
    rw [← normalHessian_eq_slice hu p 0] at h₂
    change 2*c ≤ H v v at h₂
    rw [hv,ContinuousLinearMap.zero_apply] at h₂
    linarith
  have hr : Module.finrank ℝ V = Module.finrank ℝ (V →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hb : Function.Bijective H :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr (f := H.toLinearMap)).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap hb).toContinuousLinearEquiv,rfl⟩

end Petersen
