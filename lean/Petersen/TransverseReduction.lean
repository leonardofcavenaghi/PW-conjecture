import Petersen.ReducedJets
import Petersen.ParameterDivision
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Changing transverse slices in the reduced curvature calculation

A displacement of the base point contributes only the directional derivative
of the quadratic coefficient to the cubic coefficient. A normal displacement
with vanishing linearized gradient has the same jet as the stationary graph.
-/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The gradient equation to first order determines the velocity of the
optimizing displacement whenever the normal Hessian is injective. -/
theorem velocity_of_first_order_stationarity {u : ℝ × V → ℝ} (hu : ContDiff ℝ ∞ u)
    {φ ψ : ℝ → V} (hφ : DifferentiableAt ℝ φ 0) (hψ : DifferentiableAt ℝ ψ 0)
    (h₀ : ψ 0 = φ 0) (hH : Function.Injective (normalHessian u (0,φ 0)))
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential u (s,φ s) = 0)
    (hg : deriv (fun s => normalDifferential u (s,ψ s)) 0 = 0) :
    deriv ψ 0 = deriv φ 0 := by
  let N := normalDifferential u
  have hN : ContDiff ℝ ∞ N := (hu.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  have hd (γ : ℝ → V) (hγ : DifferentiableAt ℝ γ 0) :
      deriv (fun s => N (s,γ s)) 0 = fderiv ℝ N (0,γ 0) (1,deriv γ 0) :=
    ((hN.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0:ℝ)).prodMk hγ.hasDerivAt)).deriv
  have he : (fun s => N (s,φ s)) =ᶠ[𝓝 0] (fun _ => 0) := hs
  have hφ' := (hd φ hφ).symm.trans (he.deriv_eq.trans (deriv_const _ _))
  have hψ' := (hd ψ hψ).symm.trans hg
  rw [h₀] at hψ'
  have hdif := congrArg₂ (·-·) hψ' hφ'
  dsimp only at hdif
  rw [← map_sub,sub_self,
    show ((1,deriv ψ 0) - (1,deriv φ 0) : ℝ × V) = (0,deriv ψ 0 - deriv φ 0) by ext <;> simp] at hdif
  apply hH
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans hdif)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]

private theorem square_coefficients {f : ℝ → ℝ} (hf : ContDiffAt ℝ 3 f 0) :
    iteratedDeriv 2 (fun s => s^2 * f s) 0 = 2 * f 0 ∧
    iteratedDeriv 3 (fun s => s^2 * f s) 0 = 6 * deriv f 0 := by
  have hd (n : ℕ) (hn : n ≤ 3) :
      iteratedDeriv n (fun s => s^2 * f s) 0 =
        ∑ i ∈ Finset.range (n+1), n.choose i * iteratedDeriv i (fun s : ℝ => s^2) 0 *
          iteratedDeriv (n-i) f 0 :=
    iteratedDeriv_fun_mul ((contDiffAt_id.pow 2).of_le (m := n) (n := ∞) (by exact_mod_cast le_top))
      (hf.of_le (by exact_mod_cast hn))
  constructor
  · rw [hd 2 (by decide)]
    norm_num [Finset.sum_range_succ,iteratedDeriv_fun_pow_zero]
  · rw [hd 3 (by decide)]
    norm_num [Finset.sum_range_succ,iteratedDeriv_fun_pow_zero]

/-- When the base point drifts with the deformation, the quadratic
coefficient is independent of its velocity. The cubic coefficient changes
by the derivative of the quadratic coefficient applied to that velocity. -/
theorem reduced_base_displacement {m : ℝ × Y → ℝ} (hm : ContDiff ℝ ∞ m)
    (hm₀ : ∀ y, m (0,y) = 0) (hm₁ : ∀ y, parameterDerivative m (0,y) = 0)
    {γ : ℝ → Y} (hγ : ContDiffAt ℝ 3 γ 0) :
    let Q := fun y => iteratedDeriv 2 (fun s => m (s,y)) 0 / 2
    let C := fun y => iteratedDeriv 3 (fun s => m (s,y)) 0 / 6
    iteratedDeriv 2 (fun s => m (s,γ s)) 0 / 2 = Q (γ 0) ∧
    iteratedDeriv 3 (fun s => m (s,γ s)) 0 / 6 = C (γ 0) + fderiv ℝ Q (γ 0) (deriv γ 0) := by
  obtain ⟨H,hH,hEq⟩ := smooth_parameter_square_division hm hm₀ hm₁
  have hcoeff (δ : ℝ → Y) (hδ : ContDiffAt ℝ 3 δ 0) :
      iteratedDeriv 2 (fun s => m (s,δ s)) 0 / 2 = H (0,δ 0) ∧
      iteratedDeriv 3 (fun s => m (s,δ s)) 0 / 6 = fderiv ℝ H (0,δ 0) (1,deriv δ 0) := by
    have h := square_coefficients ((hH.of_le (by decide)).contDiffAt.comp (x := (0:ℝ))
      (contDiffAt_id.prodMk hδ))
    have he : (fun s => m (s,δ s)) = fun s => s^2*H (s,δ s) := funext fun s => hEq s (δ s)
    have hd := ((hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_id (0:ℝ)).prodMk (hδ.differentiableAt (by decide)).hasDerivAt)).deriv
    simp only [Function.comp_def,id_eq] at h hd
    rw [he]
    exact ⟨by linarith only [h.1],by rw [← hd]; linarith only [h.2]⟩
  have hQ : (fun y => iteratedDeriv 2 (fun s => m (s,y)) 0 / 2) = fun y => H (0,y) :=
    funext fun y => (hcoeff (fun _ => y) contDiffAt_const).1
  have hC (y : Y) : iteratedDeriv 3 (fun s => m (s,y)) 0 / 6 = fderiv ℝ H (0,y) (1,0) := by
    simpa using (hcoeff (fun _ => y) contDiffAt_const).2
  have hd := ((hH.differentiable (by simp) (0,γ 0)).hasFDerivAt.comp (γ 0)
    (hasFDerivAt_prodMk_right (0:ℝ) (γ 0))).fderiv
  dsimp only
  rw [hQ]
  refine ⟨(hcoeff γ hγ).1.trans (congrFun hQ (γ 0)).symm, ?_⟩
  change fderiv ℝ (fun y => H (0,y)) (γ 0) = _ at hd
  rw [(hcoeff γ hγ).2,hC,hd]
  simpa using map_add (fderiv ℝ H (0,γ 0)) ((1,0) : ℝ × Y) (0,deriv γ 0)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [ProperSpace Y] in
/-- At an intersection with the first stationary graph, the normal gradient
in the second slice sees only the variation of the reduced value in the base. -/
private theorem slice_gradient {u : (ℝ × Y) × V → ℝ} {B : ℝ × W → Y} {K : ℝ × W → V}
    (hu : ContDiff ℝ ∞ u) (hB : ContDiff ℝ ∞ B) (hK : ContDiff ℝ ∞ K)
    (q : ℝ × W) (hzero : K q = 0) (hstat : normalDifferential u ((q.1,B q),0) = 0) :
    normalDifferential (fun r => u ((r.1,B r),K r)) q =
      normalDifferential (fun r => u ((r.1,B r),0)) q := by
  let D := fderiv ℝ u ((q.1,B q),0)
  let Θ := fun r : ℝ × W => (r.1,B r)
  have hΘ : ContDiff ℝ ∞ Θ := contDiff_fst.prodMk hB
  have dh := (hΘ.differentiable (by simp) q).hasFDerivAt
  have hF := (hu.differentiable (by simp) ((q.1,B q),K q)).hasFDerivAt.comp q
    (dh.prodMk (hK.differentiable (by simp) q).hasFDerivAt)
  have hG := (hu.differentiable (by simp) ((q.1,B q),0)).hasFDerivAt.comp q
    (dh.prodMk (hasFDerivAt_const (0:V) q))
  have hno (v : V) : D (0,v) = 0 := congrArg (fun d : V →L[ℝ] ℝ => d v) hstat
  ext w
  change fderiv ℝ (fun r => u ((r.1,B r),K r)) q (0,w) =
    fderiv ℝ (fun r => u ((r.1,B r),0)) q (0,w)
  have dF : fderiv ℝ (fun r => u ((r.1,B r),K r)) q = _ := hF.fderiv
  have dG : fderiv ℝ (fun r => u ((r.1,B r),0)) q = _ := hG.fderiv
  rw [dF,dG,hzero]
  change D (fderiv ℝ Θ q (0,w),fderiv ℝ K q (0,w)) = D (fderiv ℝ Θ q (0,w),0)
  rw [show (fderiv ℝ Θ q (0,w),fderiv ℝ K q (0,w)) =
    (fderiv ℝ Θ q (0,w),0) + (0,fderiv ℝ K q (0,w)) by simp,map_add,hno,add_zero]

private theorem normal_parameter_square {F : ℝ × W → ℝ} (hF : ContDiff ℝ ∞ F) (q : ℝ × W) :
    normalDifferential (fun r => r.1^2 * F r) q = q.1^2 • normalDifferential F q := by
  rcases q with ⟨s,w⟩
  have hsc : ContDiff ℝ ∞ (fun r : ℝ × W => r.1^2 * F r) := (contDiff_fst.pow 2).mul hF
  rw [normalDifferential_eq hsc,normalDifferential_eq hF]
  have hd := ((hF.differentiable (by simp) (s,w)).hasFDerivAt.comp w
    (hasFDerivAt_prodMk_right s w))
  exact (hd.const_mul (s^2)).fderiv.trans (congrArg (fun L => s^2 • L) hd.fderiv.symm)

/-- Compare a stationary graph in a transverse slice with the reduced
function in coordinates centered at the first stationary graph. The second
normal coordinate is allowed to mix both normal and tangential directions.
Its transverse derivative needs to be invertible only at the initial point. -/
theorem transverse_slice_coefficients [CompleteSpace W] [CompleteSpace V]
    {u : (ℝ × Y) × V → ℝ} {B : ℝ × W → Y} {K : ℝ × W → V}
    (hu : ContDiff ℝ ∞ u) (hB : ContDiff ℝ ∞ B) (hK : ContDiff ℝ ∞ K)
    (hK₀ : K (0,0) = 0)
    (hT : (fderiv ℝ K (0,0) ∘L ContinuousLinearMap.inr ℝ ℝ W).IsInvertible)
    (hstat : ∀ᶠ p in 𝓝 ((0:ℝ),B (0,0)), normalDifferential u (p,0) = 0)
    (hm₀ : ∀ y, u ((0,y),0) = 0)
    (hm₁ : ∀ y, parameterDerivative (fun p => u (p,0)) (0,y) = 0)
    {φ : ℝ → W} (hφ : ContDiffAt ℝ 4 φ 0) (hφ₀ : φ 0 = 0)
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential (fun r => u ((r.1,B r),K r)) (s,φ s) = 0)
    (hHess : Function.Injective (normalHessian (fun r => u ((r.1,B r),K r)) (0,0))) :
    let v := fun s => u ((s,B (s,φ s)),K (s,φ s))
    let Q := fun y => iteratedDeriv 2 (fun s => u ((s,y),0)) 0 / 2
    let C := fun y => iteratedDeriv 3 (fun s => u ((s,y),0)) 0 / 6
    iteratedDeriv 2 v 0 / 2 = Q (B (0,0)) ∧
      (fderiv ℝ Q (B (0,0)) = 0 → iteratedDeriv 3 v 0 / 6 = C (B (0,0))) := by
  let m := fun p : ℝ × Y => u (p,0)
  let v := fun r : ℝ × W => u ((r.1,B r),K r)
  let Θ := fun r : ℝ × W => (r.1,B r)
  have hm : ContDiff ℝ ∞ m := hu.comp (contDiff_id.prodMk contDiff_const)
  have hΘ : ContDiff ℝ ∞ Θ := contDiff_fst.prodMk hB
  have hv : ContDiff ℝ ∞ v := hu.comp (hΘ.prodMk hK)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hk := hK.contDiffAt (x := ((0:ℝ),(0:W)))
  let η := hk.implicitFunction hn hT
  have hη₀ : η 0 = 0 := hk.implicitFunction_apply_self hn hT
  have hη : ContDiffAt ℝ ∞ η 0 := hk.contDiffAt_implicitFunction hn hT
  have hKe : ∀ᶠ s in 𝓝 0, K (s,η s) = 0 := by simpa [hK₀,η] using hk.eventually_apply_implicitFunction hn hT
  let γ := fun s => B (s,η s)
  have hc : ContDiffAt ℝ ∞ (fun s => (s,η s)) 0 := contDiffAt_id.prodMk hη
  have hγ : ContDiffAt ℝ ∞ γ 0 := hB.contDiffAt.comp 0 hc
  have hγ₀ : γ 0 = B (0,0) := by simp [γ,hη₀]
  have ht : Tendsto (fun s => (s,γ s)) (𝓝 0) (𝓝 (0,B (0,0))) :=
    hγ₀ ▸ (contDiffAt_id.prodMk hγ).continuousAt
  obtain ⟨H,hH,hEq⟩ := smooth_parameter_square_division hm hm₀ hm₁
  have hF : ContDiff ℝ ∞ (H ∘ Θ) := hH.comp hΘ
  have hEq' : (fun r : ℝ × W => u ((r.1,B r),0)) = fun r => r.1^2 * (H ∘ Θ) r :=
    funext fun r => hEq r.1 (B r)
  have hgrad : (fun s => normalDifferential v (s,η s)) =ᶠ[𝓝 0]
      fun s => s^2 • normalDifferential (H ∘ Θ) (s,η s) := by
    filter_upwards [hKe,ht hstat] with s hk hs
    exact (slice_gradient hu hB hK (s,η s) hk hs).trans (hEq' ▸ normal_parameter_square hF (s,η s))
  have hN : ContDiff ℝ ∞ (normalDifferential (H ∘ Θ)) :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  have hD := (((hasDerivAt_id (0:ℝ)).pow 2).smul
    ((hN.contDiffAt.comp 0 hc).differentiableAt (by simp)).hasDerivAt).deriv
  have hforce : deriv (fun s => normalDifferential v (s,η s)) 0 = 0 := by
    apply hgrad.deriv_eq.trans
    simpa using hD
  have hvel := velocity_of_first_order_stationarity hv (hφ.differentiableAt (by decide))
    (hη.differentiableAt (by simp)) (hη₀.trans hφ₀.symm) (hφ₀ ▸ hHess) hs hforce
  have heq : (fun s => v (s,η s)) =ᶠ[𝓝 0] fun s => m (s,γ s) := by
    filter_upwards [hKe] with s hs
    simp [v,m,γ,hs]
  have same (n : ℕ) (hn : n < 4) :
      iteratedDeriv n (fun s => v (s,φ s)) 0 = iteratedDeriv n (fun s => m (s,γ s)) 0 := by
    exact (reduced_jets_compare hv hφ (hη.of_le (by decide)) (hη₀.trans hφ₀.symm) hvel
      (hs.mono fun s h => (normalDifferential_eq hv s _).symm.trans h) n hn).symm.trans (heq.iteratedDeriv_eq n)
  have hbase := reduced_base_displacement hm hm₀ hm₁ (hγ.of_le (by decide))
  dsimp only at hbase ⊢
  rw [hγ₀] at hbase
  refine ⟨(congrArg (·/2) (same 2 (by decide))).trans hbase.1,fun hQ => ?_⟩
  have h := (congrArg (·/6) (same 3 (by decide))).trans hbase.2
  simpa only [m,hQ,ContinuousLinearMap.zero_apply,add_zero] using h

end Petersen
