import Petersen.BackgroundMetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth relative-angle corrections on the sphere product

The cosine factor of a smooth even periodic function is smooth within the
closed interval, including the parallel and antiparallel configurations.
-/

noncomputable section
open Set Filter Real Function MeasureTheory Manifold
open scoped Topology ContDiff Interval

namespace Petersen.RelativeExtension

/-- Weighted chord integral used to extend a divided difference across its diagonal. -/
private def chord (a : ℝ) (m : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in 0..1, t^m * g (a + t*(x-a))

private theorem chord_deriv (a x : ℝ) (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    HasDerivAt (chord a m g) (chord a (m+1) (deriv g) x) x := by
  let S := Icc (x-1) (x+1)
  let F (y t : ℝ) := t^m * g (a+t*(y-a))
  let G (y t : ℝ) := t^(m+1) * deriv g (a+t*(y-a))
  have hgd := (contDiff_infty_iff_deriv.mp hg).2
  have hF (y : ℝ) : Continuous (F y) := by dsimp [F]; fun_prop (disch := exact hg.continuous)
  have hG : Continuous (fun q : ℝ × ℝ => G q.1 q.2) := by
    dsimp [G]; fun_prop (disch := exact hgd.continuous)
  have hDG (y t : ℝ) : HasDerivAt (fun y => F y t) (G y t) y := by
    have u := ((hg.differentiable (by simp) _).hasDerivAt.comp y
      (((hasDerivAt_id y).sub_const a).const_mul t |>.const_add a)).const_mul (t^m)
    convert u using 1
    simp [G, pow_succ]
    ring
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_Icc (α := ℝ) (a := 0) (b := 1))).bddAbove_image
    (f := fun q : ℝ × ℝ => ‖G q.1 q.2‖) (K := S ×ˢ Icc 0 1)
    hG.norm.continuousOn
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (F := F) (F' := G) (bound := fun _ => C)
    (Icc_mem_nhds (by linarith : x-1 < x) (by linarith : x < x+1))
    (.of_forall fun y => (hF y).aestronglyMeasurable) ((hF x).intervalIntegrable _ _)
    ((hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun t ht y hy => hC ⟨(y,t),⟨hy,by simpa [uIoc_of_le zero_le_one] using Ioc_subset_Icc_self ht⟩,rfl⟩)
    intervalIntegrable_const (.of_forall fun t _ y _ => hDG y t)).2

private theorem chord_contDiff (a : ℝ) (m : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (chord a m g) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing g m with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (chord_deriv a x m hg).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x => (chord_deriv a x m hg).differentiableAt, by simp, ?_⟩
    rw [show deriv (chord a m g) = _ from funext fun x => (chord_deriv a x m hg).deriv]
    exact ih _ (contDiff_infty_iff_deriv.mp hg).2

private theorem chord_zero_mul (a x : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    chord a 0 (deriv g) x * (x-a) = g x - g a := by
  have hd (t : ℝ) : HasDerivAt (fun t => g (a+t*(x-a))) (deriv g (a+t*(x-a))*(x-a)) t := by
    simpa [Function.comp_def] using ((hg.differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).mul_const (x-a)).const_add a))
  have hc : Continuous (fun t => deriv g (a+t*(x-a))*(x-a)) :=
    ((contDiff_infty_iff_deriv.mp hg).2.continuous.comp (by fun_prop : Continuous (fun t : ℝ => a+t*(x-a)))).mul continuous_const
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)
  simpa [chord, intervalIntegral.integral_mul_const] using H

/-- Two angles with the same cosine have the same value under even periodic data. -/
theorem eq_of_cos_eq {f : ℝ → ℝ} (hp : Periodic f (2*π)) (he : ∀ x, f (-x) = f x)
    {x y : ℝ} (hxy : cos x = cos y) : f x = f y := by
  obtain ⟨k, h | h⟩ := Real.cos_eq_cos_iff.mp hxy
  · rw [h,show 2*(k:ℝ)*π + x = x + k*(2*π) by ring, hp.int_mul k x]
  · rw [h,show 2*(k:ℝ)*π - x = -x + k*(2*π) by ring, hp.int_mul k (-x), he]

private theorem deriv_periodic {f : ℝ → ℝ} {T : ℝ} (h : Periodic f T) : Periodic (deriv f) T :=
  fun x => (deriv_comp_add_const f T x).symm.trans (congrFun (congrArg deriv (funext h)) x)

private theorem deriv_odd {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) :
    ∀ x, deriv f (-x) = -deriv f x := by
  intro x
  have h := congrFun (congrArg deriv (funext he)) x
  rw [deriv_comp_neg] at h
  linarith

private theorem deriv2_even {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) :
    ∀ x, deriv (deriv f) (-x) = deriv (deriv f) x := by
  intro x
  have h := congrFun (congrArg deriv (funext (deriv_odd he))) x
  change deriv (fun x => deriv f (-x)) x = deriv (-(deriv f)) x at h
  simpa only [deriv_comp_neg, deriv.neg, neg_inj] using h

/-- Differentiation with respect to the relative cosine, in angular coordinates. -/
private def cosDerivative (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if sin x = 0 then -(deriv (deriv f) x) / cos x else -(deriv f x) / sin x

private theorem cosDerivative_periodic {f : ℝ → ℝ} (hp : Periodic f (2*π)) :
    Periodic (cosDerivative f) (2*π) := fun x => by
  simp [cosDerivative, deriv_periodic hp x, deriv_periodic (deriv_periodic hp) x]

private theorem cosDerivative_even {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (x : ℝ) :
    cosDerivative f (-x) = cosDerivative f x := by
  simp [cosDerivative,deriv_odd he,deriv2_even he,div_neg,neg_div]

private theorem cosDerivative_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2*π)) (he : ∀ x, f (-x) = f x) : ContDiff ℝ ∞ (cosDerivative f) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  have h₁ := (contDiff_infty_iff_deriv.mp hf).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  by_cases ha : sin a = 0
  · have hc : cos a ≠ 0 := by rcases sin_eq_zero_iff_cos_eq.mp ha with h | h <;> rw [h] <;> norm_num
    have hzero : deriv f a = 0 := by
      have hrefl : (fun y => f (a-y)) = fun y => f (a+y) := funext fun y =>
        eq_of_cos_eq hp he (by simp [cos_sub,cos_add,ha])
      have h := congrFun (congrArg deriv hrefl) 0
      simp only [deriv_comp_const_sub,deriv_comp_const_add,sub_zero,add_zero] at h
      linarith
    let U := chord a 0 (deriv (deriv f))
    let V := chord a 0 cos
    have hu (y : ℝ) : U y * (y-a) = deriv f y := by simpa [U, hzero] using chord_zero_mul a y h₁
    have hv (y : ℝ) : V y * (y-a) = sin y := by
      simpa [V,ha,Real.deriv_sin] using chord_zero_mul a y contDiff_sin
    have hv₀ : V a = cos a := by simp [V,chord]
    have hu₀ : U a = deriv (deriv f) a := by simp [U,chord]
    have hVs := chord_contDiff a 0 contDiff_cos
    have hV₀ : V a ≠ 0 := hv₀ ▸ hc
    apply ((chord_contDiff a 0 h₂).contDiffAt.neg.div hVs.contDiffAt hV₀).congr_of_eventuallyEq
    filter_upwards [hVs.continuous.continuousAt.eventually_ne hV₀] with y hy
    change cosDerivative f y = -U y / V y
    change V y ≠ 0 at hy
    by_cases hya : y = a
    · subst y; simp [cosDerivative,ha,hu₀,hv₀]
    · have hs : sin y ≠ 0 := (hv y) ▸ mul_ne_zero hy (sub_ne_zero.mpr hya)
      rw [cosDerivative,if_neg hs,← hu y,← hv y]
      field_simp [hy,sub_ne_zero.mpr hya]
  · apply (h₁.contDiffAt.neg.div contDiff_sin.contDiffAt ha).congr_of_eventuallyEq
    filter_upwards [continuous_sin.continuousAt.eventually_ne ha] with y hy
    simp [cosDerivative,hy]

/-- The unique factor through cosine on its image. -/
def factor (f : ℝ → ℝ) (r : ℝ) := f (arccos r)

theorem factor_cos {f : ℝ → ℝ} (hp : Periodic f (2*π)) (he : ∀ x, f (-x) = f x) (x : ℝ) :
    factor f (cos x) = f x :=
  eq_of_cos_eq hp he (cos_arccos (neg_one_le_cos x) (cos_le_one x))

private theorem factor_hasDerivWithinAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2*π)) (he : ∀ x, f (-x) = f x) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    HasDerivWithinAt (factor f) (factor (cosDerivative f) x) (Icc (-1:ℝ) 1) x := by
  let D := factor (cosDerivative f)
  let B := Ioo (-1:ℝ) 1
  have hB (y : ℝ) (hy : y ∈ B) : HasDerivAt (factor f) (D y) y := by
    have ha : sin (arccos y) ≠ 0 := by
      rw [sin_arccos]
      exact (sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hy.2) (sub_pos.mpr hy.1)] )).ne'
    have hd := (hf.differentiable (by simp) (arccos y)).hasDerivAt.comp y
      (hasDerivAt_arccos hy.1.ne' hy.2.ne)
    convert hd using 1
    change cosDerivative f (arccos y) = _
    rw [cosDerivative,if_neg ha,sin_arccos]
    ring
  have hfd : DifferentiableOn ℝ (factor f) B := fun y hy => (hB y hy).differentiableAt.differentiableWithinAt
  have hc : Continuous (factor f) := hf.continuous.comp continuous_arccos
  have hd : Continuous D := (cosDerivative_smooth hf hp he).continuous.comp continuous_arccos
  have hlim {L : Filter ℝ} (hle : L ≤ 𝓝 x) (hmem : B ∈ L) :
      Tendsto (deriv (factor f)) L (𝓝 (D x)) :=
    (hd.continuousAt.tendsto.mono_left hle).congr' (mem_of_superset hmem (fun y hy => (hB y hy).deriv.symm))
  rcases eq_or_lt_of_le hx.1 with hl | hl
  · subst x
    have hmem : B ∈ 𝓝[>] (-1:ℝ) := Ioo_mem_nhdsGT (by norm_num)
    exact (hasDerivWithinAt_Ici_of_tendsto_deriv hfd hc.continuousWithinAt hmem
      (hlim nhdsWithin_le_nhds hmem)).mono Icc_subset_Ici_self
  rcases eq_or_lt_of_le hx.2 with hr | hr
  · subst x
    have hmem : B ∈ 𝓝[<] (1:ℝ) := Ioo_mem_nhdsLT (by norm_num)
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv hfd hc.continuousWithinAt hmem
      (hlim nhdsWithin_le_nhds hmem)).mono Icc_subset_Iic_self
  exact (hB x ⟨hl,hr⟩).hasDerivWithinAt

/-- Smoothness of the cosine factor includes the two endpoints of the interval. -/
theorem factor_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f (2*π))
    (he : ∀ x, f (-x) = f x) : ContDiffOn ℝ ∞ (factor f) (Icc (-1:ℝ) 1) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing f with
  | zero => exact contDiffOn_zero.mpr (hf.continuous.comp continuous_arccos).continuousOn
  | succ n ih =>
    have hu := uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 1)
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hu]
    have hd := fun x hx => factor_hasDerivWithinAt hf hp he (x := x) hx
    refine ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp, ?_⟩
    apply (ih (cosDerivative_smooth hf hp he) (cosDerivative_periodic hp) (cosDerivative_even he)).congr
    exact fun x hx => (hd x hx).derivWithin (hu x hx)

/-- Rotation-invariant cosine of the relative angle of the two sphere points. -/
def relativeCos (p : Total) : ℝ := inner ℝ p.1.val p.2.val

theorem relativeCos_mem (p : Total) : relativeCos p ∈ Icc (-1:ℝ) 1 := by
  apply abs_le.mp
  simpa [relativeCos, mem_sphere_zero_iff_norm.mp p.1.property,
    mem_sphere_zero_iff_norm.mp p.2.property] using norm_inner_le_norm (𝕜 := ℝ) p.1.val p.2.val

theorem relativeCos_smooth : ContMDiff totalModel 𝓘(ℝ) ∞ relativeCos := by
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have h : ContMDiff (𝓡 2) 𝓘(ℝ,Cheeger.E₃) ∞ (Subtype.val : Sphere₂ → Cheeger.E₃) := contMDiff_coe_sphere
  have hi : ContDiff ℝ ∞ (fun q : Cheeger.E₃ × Cheeger.E₃ => inner ℝ q.1 q.2) :=
    contDiff_fst.inner ℝ contDiff_snd
  exact hi.contMDiff.comp ((h.comp contMDiff_fst).prodMk_space (h.comp contMDiff_snd))

/-- The correction agreeing on every flat torus with the given angular data. -/
def extend (f : ℝ → ℝ) (p : Total) : ℝ := factor f (relativeCos p)

theorem extend_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f (2*π))
    (he : ∀ x, f (-x) = f x) : ContMDiff totalModel 𝓘(ℝ) ∞ (extend f) :=
  (factor_smooth hf hp he).contMDiffOn.comp_contMDiff relativeCos_smooth relativeCos_mem

theorem extend_eq_of_relativeCos {f : ℝ → ℝ} (hp : Periodic f (2*π))
    (he : ∀ x, f (-x) = f x) {p : Total} {δ : ℝ} (h : relativeCos p = cos δ) :
    extend f p = f δ := by rw [extend,h,factor_cos hp he]

/-- Along a common great circle the extension evaluates on the difference of longitudes. -/
theorem extend_on_greatCircle {f : ℝ → ℝ} (hp : Periodic f (2*π)) (he : ∀ x, f (-x) = f x)
    (u v : Cheeger.E₃) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0)
    (p : Total) (α β : ℝ) (h₁ : p.1.val = cos α • u + sin α • v)
    (h₂ : p.2.val = cos β • u + sin β • v) : extend f p = f (β-α) := by
  apply extend_eq_of_relativeCos hp he
  have hvu : inner ℝ v u = 0 := (real_inner_comm u v).trans huv
  simp only [relativeCos,h₁,h₂,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,hu,hv,huv,hvu,cos_sub]
  ring

end Petersen.RelativeExtension
