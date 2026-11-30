import Petersen.NormalMinimum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Comparing the quadratic coefficients at moving stationary planes -/

noncomputable section
open Filter Topology
open scoped ContDiff

namespace Petersen.GaugeComparison
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "P" => ℝ × V
private abbrev timeVector : P := (1,0)
private abbrev normalVector (v : V) : P := (0,v)

def timeVariation (u : P → ℝ) (z : V) : ℝ := deriv (fun s => u (s,z)) 0

private theorem graph_deriv (u : P → ℝ) (hu : ContDiff ℝ ∞ u) {φ : ℝ → V} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ s) : deriv (fun s => u (s,φ s)) s =
      fderiv ℝ u (s,φ s) (1,deriv φ s) :=
  ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk hφ.hasDerivAt)).deriv

private theorem timeVariation_eq {u : P → ℝ} (hu : ContDiff ℝ ∞ u) (z : V) :
    timeVariation u z = fderiv ℝ u (0,z) timeVector := by
  simpa [timeVariation] using graph_deriv u hu (φ := fun _ => z) (s := 0) (differentiableAt_const _)

private theorem eval_deriv {u : P → ℝ} (hu : ContDiff ℝ ∞ u) (z k : P) :
    HasFDerivAt (fun p => fderiv ℝ u p k)
      ((ContinuousLinearMap.apply ℝ ℝ k).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
  (ContinuousLinearMap.apply ℝ ℝ k).hasFDerivAt.comp z
    ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt

private theorem mixed (u : P → ℝ) (hu : ContDiff ℝ ∞ u) (z v : V) :
    fderiv ℝ (timeVariation u) z v = fderiv ℝ (fderiv ℝ u) (0,z) (normalVector v) timeVector := by
  rw [funext (timeVariation_eq hu)]
  exact congrArg (fun d : V →L[ℝ] ℝ => d v) <|
    ((eval_deriv hu (0,z) timeVector).comp z (hasFDerivAt_prodMk_right 0 z)).fderiv

private theorem normal₂ (u : P → ℝ) (hu : ContDiff ℝ ∞ u) (z v w : V) :
    fderiv ℝ (fderiv ℝ (fun y : V => u (0,y))) z v w =
      fderiv ℝ (fderiv ℝ u) (0,z) (normalVector v) (normalVector w) := by
  let I := ContinuousLinearMap.inr ℝ ℝ V
  have h₁ : fderiv ℝ (fun y : V => u (0,y)) = fun y => (fderiv ℝ u (0,y)).comp I :=
    funext fun y => ((hu.differentiable (by simp) _).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (0:ℝ) y)).fderiv
  have d := (((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (0,z)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_right (0:ℝ) z)).clm_comp (hasFDerivAt_const I z)
  rw [h₁]
  simpa [I] using congrArg (fun d : V →L[ℝ] V →L[ℝ] ℝ => d v w) d.fderiv

private theorem stat_deriv {u : P → ℝ} (hu : ContDiff ℝ ∞ u) {φ : ℝ → V} (hφ : DifferentiableAt ℝ φ 0)
    (hstat : ∀ᶠ s in 𝓝 0, normalDifferential u (s,φ s) = 0) (w : V) :
    fderiv ℝ (fderiv ℝ u) (0,φ 0) (1,deriv φ 0) (normalVector w) = 0 := by
  have h := (eval_deriv hu (0,φ 0) (normalVector w)).comp_hasDerivAt 0
    ((hasDerivAt_id (0:ℝ)).prodMk hφ.hasDerivAt)
  have he : (fun s => fderiv ℝ u (s,φ s) (normalVector w)) =ᶠ[𝓝 0] (fun _ => 0) :=
    hstat.mono fun s hs => congrArg (fun f : V →L[ℝ] ℝ => f w) hs
  exact h.deriv.symm.trans (he.deriv_eq.trans (deriv_const _ _))

private theorem envelope {u : P → ℝ} (hu : ContDiff ℝ ∞ u) {φ : ℝ → V} (hφ : ContDiffAt ℝ 1 φ 0)
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential u (s,φ s) = 0) :
    iteratedDeriv 2 (fun s => u (s,φ s)) 0 =
      fderiv ℝ (fderiv ℝ u) (0,φ 0) (1,deriv φ 0) timeVector := by
  have h := (eval_deriv hu (0,φ 0) timeVector).comp_hasDerivAt 0
    ((hasDerivAt_id (0:ℝ)).prodMk ((hφ.differentiableAt (by simp)).hasDerivAt))
  have he : deriv (fun s => u (s,φ s)) =ᶠ[𝓝 0] (fun s => fderiv ℝ u (s,φ s) timeVector) := by
    filter_upwards [hs, hφ.eventually (by simp)] with s h hsmooth
    rw [graph_deriv u hu (hsmooth.differentiableAt (by simp)),
      show ((1,deriv φ s) : P) = timeVector + normalVector (deriv φ s) by simp,
      map_add,show fderiv ℝ u (s,φ s) (normalVector (deriv φ s)) = 0 from
        congrArg (fun f : V →L[ℝ] ℝ => f (deriv φ s)) h,add_zero]
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using he.deriv_eq.trans h.deriv

/-- Two scalar plane-graph curvatures with the same background and the same
normal derivative of the first variation have the same minimizing velocity.
The normalized second reduced coefficients differ by their fixed-plane
coefficients. The stationary graphs may be chosen independently. -/
theorem compare_stationary {u v : P → ℝ} {φ ψ : ℝ → V} {z : V}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hφ : ContDiffAt ℝ 1 φ 0) (hψ : ContDiffAt ℝ 1 ψ 0)
    (hφ₀ : φ 0 = z) (hψ₀ : ψ 0 = z) (hbg : ∀ y, u (0,y) = v (0,y))
    (hforce : fderiv ℝ (timeVariation u) z = fderiv ℝ (timeVariation v) z)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ (fun y : V => u (0,y))) z))
    (hstat : ∀ᶠ s in 𝓝 0, normalDifferential u (s,φ s) = 0)
    (hstat' : ∀ᶠ s in 𝓝 0, normalDifferential v (s,ψ s) = 0) :
    deriv φ 0 = deriv ψ 0 ∧
    (iteratedDeriv 2 (fun s => u (s,φ s)) 0 - iteratedDeriv 2 (fun s => v (s,ψ s)) 0)/2 =
      (iteratedDeriv 2 (fun s => u (s,z)) 0 - iteratedDeriv 2 (fun s => v (s,z)) 0)/2 := by
  let H := fderiv ℝ (fderiv ℝ u) (0,z)
  let J := fderiv ℝ (fderiv ℝ v) (0,z)
  have hm (w : V) : H (normalVector w) timeVector = J (normalVector w) timeVector :=
    (mixed u hu z w).symm.trans <| (congrArg (fun d : V →L[ℝ] ℝ => d w) hforce).trans (mixed v hv z w)
  have hn (w a : V) : H (normalVector w) (normalVector a) = J (normalVector w) (normalVector a) := by
    rw [← normal₂ u hu,← normal₂ v hv,funext hbg]
  have hs (w : V) : H timeVector (normalVector w) = J timeVector (normalVector w) := by
    rw [show H timeVector (normalVector w) = H (normalVector w) timeVector from
      hu.contDiffAt.isSymmSndFDerivAt (by simp; decide) _ _,
      show J timeVector (normalVector w) = J (normalVector w) timeVector from
      hv.contDiffAt.isSymmSndFDerivAt (by simp; decide) _ _, hm]
  have dec (a : V) : ((1,a) : P) = timeVector + normalVector a := by simp
  have he : deriv φ 0 = deriv ψ 0 := by
    apply hinj
    ext w
    have h₁ := stat_deriv hu (hφ.differentiableAt (by simp)) hstat w
    have h₂ := stat_deriv hv (hψ.differentiableAt (by simp)) hstat' w
    rw [hφ₀] at h₁
    rw [hψ₀] at h₂
    change H _ _ = 0 at h₁
    change J _ _ = 0 at h₂
    rw [dec,map_add,ContinuousLinearMap.add_apply,hs,hn] at h₁
    rw [dec,map_add,ContinuousLinearMap.add_apply] at h₂
    rw [normal₂ u hu,normal₂ u hu,hn,hn]
    linarith only [h₁,h₂]
  refine ⟨he,?_⟩
  have fixed (f : P → ℝ) (hf : ContDiff ℝ ∞ f) :
      iteratedDeriv 2 (fun s => f (s,z)) 0 = fderiv ℝ (fderiv ℝ f) (0,z) timeVector timeVector := by
    have eqd : deriv (fun s => f (s,z)) = fun s => fderiv ℝ f (s,z) timeVector :=
      funext fun s => by simpa using graph_deriv f hf (φ := fun _ => z) (s := s) (differentiableAt_const _)
    rw [show iteratedDeriv 2 (fun s => f (s,z)) = deriv (deriv (fun s => f (s,z))) by simp [iteratedDeriv_succ],eqd]
    have ht : HasDerivAt (fun s : ℝ => (s,z)) timeVector 0 :=
      (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z)
    exact ((eval_deriv hf (0,z) timeVector).comp_hasDerivAt (0:ℝ) ht).deriv
  rw [envelope hu hφ hstat,envelope hv hψ hstat',hφ₀,hψ₀,fixed u hu,fixed v hv]
  change (H _ _ - J _ _)/2 = _
  rw [he,dec,map_add,ContinuousLinearMap.add_apply,map_add,ContinuousLinearMap.add_apply,hm]
  ring

end Petersen.GaugeComparison
