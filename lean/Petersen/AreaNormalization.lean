import Petersen.ReducedJets
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Multiplying by the squared frame area in Section 4 -/

noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace Petersen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem normal_smooth {u : ℝ × V → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (normalDifferential u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

private theorem normal_mul {A u : ℝ × V → ℝ} (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) :
    normalDifferential (A*u) = fun q => A q • normalDifferential u q + u q • normalDifferential A q := by
  funext q
  ext v
  simp [normalDifferential, fderiv_mul (hA.differentiable (by simp) q) (hu.differentiable (by simp) q)]

private theorem graph_stationary_derivative {N : ℝ × V → (V →L[ℝ] ℝ)} {φ : ℝ → V}
    (hN : ContDiff ℝ ∞ N) (hφ : DifferentiableAt ℝ φ 0)
    (hstat : ∀ᶠ s in 𝓝 0, N (s,φ s) = 0) :
    fderiv ℝ N (0,φ 0) (1,deriv φ 0) = 0 := by
  have hd := ((hN.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (HasDerivAt.prodMk (hasDerivAt_id (0:ℝ)) hφ.hasDerivAt))
  have he : (fun s => N (s,φ s)) =ᶠ[𝓝 0] fun _ => 0 := hstat
  exact hd.deriv.symm.trans (he.deriv_eq.trans (deriv_const _ _))

/-- At a zero with zero differential, multiplication by a nonzero area
factor preserves the first-order motion of a nondegenerate stationary plane. -/
theorem normal_velocity_mul_at {A u : ℝ × V → ℝ} {φ ψ : ℝ → V} {z : V}
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u)
    (hφ : DifferentiableAt ℝ φ 0) (hψ : DifferentiableAt ℝ ψ 0) (hzφ : φ 0 = z) (hzψ : ψ 0 = z)
    (hA₀ : A (0,z) ≠ 0) (hu₀ : u (0,z) = 0) (hdu : fderiv ℝ u (0,z) = 0)
    (hinj : Function.Injective (normalHessian u (0,z)))
    (hsφ : ∀ᶠ s in 𝓝 0, normalDifferential u (s,φ s) = 0)
    (hsψ : ∀ᶠ s in 𝓝 0, normalDifferential (A*u) (s,ψ s) = 0) :
    deriv ψ 0 = deriv φ 0 := by
  have hN : normalDifferential u (0,z) = 0 := by simp [normalDifferential,hdu]
  have hD : fderiv ℝ (normalDifferential (A*u)) (0,z) =
      A (0,z) • fderiv ℝ (normalDifferential u) (0,z) := by
    have hdA := hA.differentiable (by simp) (0,z)
    have hdu' := hu.differentiable (by simp) (0,z)
    have hdNA := (normal_smooth hA).differentiable (by simp) (0,z)
    have hdNu := (normal_smooth hu).differentiable (by simp) (0,z)
    rw [normal_mul hA hu]
    have hd := (hdA.hasFDerivAt.smul hdNu.hasFDerivAt).add (hdu'.hasFDerivAt.smul hdNA.hasFDerivAt)
    exact hd.fderiv.trans (by simp [hu₀,hdu,hN])
  have h₁ := graph_stationary_derivative (normal_smooth hu) hφ hsφ
  have h₂ := graph_stationary_derivative (normal_smooth (hA.mul hu)) hψ hsψ
  rw [hzφ] at h₁
  change fderiv ℝ (normalDifferential (A*u)) (0,ψ 0) (1,deriv ψ 0) = 0 at h₂
  rw [hzψ, hD,ContinuousLinearMap.smul_apply, smul_eq_zero_iff_right hA₀] at h₂
  have hd := congrArg₂ (·-·) h₂ h₁
  dsimp only at hd
  rw [← map_sub, sub_self] at hd
  rw [show ((1,deriv ψ 0) - (1,deriv φ 0) : ℝ × V) = (0,deriv ψ 0 - deriv φ 0) by ext <;> simp] at hd
  apply hinj
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hd

theorem normal_velocity_mul {A u : ℝ × V → ℝ} {φ ψ : ℝ → V} {z : V}
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hzφ : φ 0 = z) (hzψ : ψ 0 = z)
    (hA₀ : A (0,z) ≠ 0) (hu₀ : u (0,z) = 0) (hdu : fderiv ℝ u (0,z) = 0)
    (hinj : Function.Injective (normalHessian u (0,z)))
    (hsφ : ∀ᶠ s in 𝓝 0, normalDifferential u (s,φ s) = 0)
    (hsψ : ∀ᶠ s in 𝓝 0, normalDifferential (A*u) (s,ψ s) = 0) :
    deriv ψ 0 = deriv φ 0 :=
  normal_velocity_mul_at hA hu (hφ.differentiable (by simp) 0) (hψ.differentiable (by simp) 0) hzφ hzψ hA₀ hu₀ hdu hinj hsφ hsψ

/-- Using the true stationary graph of each function, multiplication by area
scales the quadratic coefficient by its initial value. At a zero quadratic
coefficient it scales the cubic coefficient by the same factor. -/
theorem reduced_area_coefficients_at {A u : ℝ × V → ℝ} {φ ψ : ℝ → V} {z : V}
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u)
    (hφ : ContDiffAt ℝ 4 φ 0) (hψ : ContDiffAt ℝ 4 ψ 0) (hzφ : φ 0 = z) (hzψ : ψ 0 = z)
    (hA₀ : A (0,z) ≠ 0) (hu₀ : u (0,z) = 0) (hdu : fderiv ℝ u (0,z) = 0)
    (hinj : Function.Injective (normalHessian u (0,z)))
    (hsφ : ∀ᶠ s in 𝓝 0, normalDifferential u (s,φ s) = 0)
    (hsψ : ∀ᶠ s in 𝓝 0, normalDifferential (A*u) (s,ψ s) = 0) :
    let U := fun s => u (s,φ s)
    let Vn := fun s => (A*u) (s,ψ s)
    iteratedDeriv 2 Vn 0 = A (0,z) * iteratedDeriv 2 U 0 ∧
      (iteratedDeriv 2 U 0 = 0 → iteratedDeriv 3 Vn 0 = A (0,z) * iteratedDeriv 3 U 0) := by
  have hv := normal_velocity_mul_at hA hu (hφ.differentiableAt (by decide)) (hψ.differentiableAt (by decide)) hzφ hzψ hA₀ hu₀ hdu hinj hsφ hsψ
  let l := fun s : ℝ => (s,z + s • deriv φ 0)
  have hl : ContDiff ℝ ∞ l := contDiff_id.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))
  have h₀ : u (l 0) = 0 := by simpa [l] using hu₀
  have h₁ : iteratedDeriv 1 (u ∘ l) 0 = 0 := by
    have hd := (hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
      ((hl.differentiable (by simp) 0).hasDerivAt)
    simpa [l,hdu] using hd.deriv
  have hΦ n (hn : n < 4) := reduced_jets_on_line_at hu hφ
    ((hsφ.mono fun s h => (normalDifferential_eq hu s (φ s)).symm.trans h)) n hn
  have hΨ n (hn : n < 4) := reduced_jets_on_line_at (hA.mul hu) hψ
    ((hsψ.mono fun s h => (normalDifferential_eq (hA.mul hu) s (ψ s)).symm.trans h)) n hn
  simp only [hzφ] at hΦ
  simp only [hzψ,hv] at hΨ
  have hmul n : iteratedDeriv n (fun s => (A*u) (l s)) 0 =
      ∑ i ∈ Finset.range (n+1), n.choose i * iteratedDeriv i (A ∘ l) 0 *
        iteratedDeriv (n-i) (u ∘ l) 0 :=
    iteratedDeriv_fun_mul ((hA.comp hl).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hu.comp hl).contDiffAt.of_le (by exact_mod_cast le_top))
  have hAinit : A (l 0) = A (0,z) := by simp [l]
  dsimp only [Pi.mul_apply]
  rw [← hΦ 2 (by decide), ← hΨ 2 (by decide), ← hΦ 3 (by decide), ← hΨ 3 (by decide)]
  change iteratedDeriv 2 (fun s => (A*u) (l s)) 0 = A (0,z)*iteratedDeriv 2 (u ∘ l) 0 ∧
    (iteratedDeriv 2 (u ∘ l) 0 = 0 → iteratedDeriv 3 (fun s => (A*u) (l s)) 0 =
      A (0,z)*iteratedDeriv 3 (u ∘ l) 0)
  constructor
  · rw [hmul]; norm_num [Finset.sum_range_succ, h₁,h₀,hAinit, Function.comp_apply]
  · intro h₂
    rw [hmul]; norm_num [Finset.sum_range_succ, h₁,h₂,h₀,hAinit, Function.comp_apply]

theorem reduced_area_coefficients {A u : ℝ × V → ℝ} {φ ψ : ℝ → V} {z : V}
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hzφ : φ 0 = z) (hzψ : ψ 0 = z)
    (hA₀ : A (0,z) ≠ 0) (hu₀ : u (0,z) = 0) (hdu : fderiv ℝ u (0,z) = 0)
    (hinj : Function.Injective (normalHessian u (0,z)))
    (hsφ : ∀ᶠ s in 𝓝 0, normalDifferential u (s,φ s) = 0)
    (hsψ : ∀ᶠ s in 𝓝 0, normalDifferential (A*u) (s,ψ s) = 0) :
    let U := fun s => u (s,φ s)
    let Vn := fun s => (A*u) (s,ψ s)
    iteratedDeriv 2 Vn 0 = A (0,z) * iteratedDeriv 2 U 0 ∧
      (iteratedDeriv 2 U 0 = 0 → iteratedDeriv 3 Vn 0 = A (0,z) * iteratedDeriv 3 U 0) :=
  reduced_area_coefficients_at hA hu (hφ.contDiffAt.of_le (by decide)) (hψ.contDiffAt.of_le (by decide)) hzφ hzψ hA₀ hu₀ hdu hinj hsφ hsψ

end Petersen
