import Petersen.DirectionalJetRegularity
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! # Substitution of a cubic deformation parameter into a smooth two-parameter germ -/

noncomputable section
namespace Petersen
open scoped ContDiff
open Filter Topology

private theorem components_jet (f : ℝ → ℝ × ℝ) (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    iteratedDeriv n f 0 = (iteratedDeriv n (fun s => (f s).1) 0,iteratedDeriv n (fun s => (f s).2) 0) := by
  have lin (L : (ℝ × ℝ) →L[ℝ] ℝ) : iteratedDeriv n (L ∘ f) 0 = L (iteratedDeriv n f 0) := by
    simp only [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_left hf.contDiffAt
      (WithTop.coe_le_coe.mpr (le_top (a:=(n:ℕ∞))))]
    rfl
  exact Prod.ext (lin (ContinuousLinearMap.fst ℝ ℝ ℝ)).symm (lin (ContinuousLinearMap.snd ℝ ℝ ℝ)).symm

/-- Adding q³ in a second independent scalar direction preserves the
linear and quadratic coefficients. The change in the cubic coefficient
is exactly the first derivative in that second direction. -/
theorem cubic_path_jet {u : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ 3 u 0) :
    let f := fun q : ℝ => u (q,q^3)
    let g := fun q : ℝ => u (q,0)
    deriv f 0=deriv g 0 ∧ iteratedDeriv 2 f 0=iteratedDeriv 2 g 0 ∧
      iteratedDeriv 3 f 0/6 - iteratedDeriv 3 g 0/6 = deriv (fun r => u (0,r)) 0 := by
  let p (r q : ℝ) := (q,r*q^3)
  have hs (r : ℝ) : ContDiff ℝ ∞ (p r) := by dsimp [p]; fun_prop
  have h0 (r : ℝ) : p r 0=0 := by simp [p]
  have h1 (r : ℝ) : deriv (p r) 0=(1,0) := by
    have e := components_jet (p r) (hs r) 1
    simp only [iteratedDeriv_one,p] at e
    rw [e]; simp
  have h2 (r : ℝ) : iteratedDeriv 2 (p r) 0=0 := by
    rw [components_jet _ (hs r)]
    apply Prod.ext <;> norm_num [p,iteratedDeriv_fun_id,iteratedDeriv_const_mul_field,iteratedDeriv_pow, Nat.descFactorial]
  have h3 (r : ℝ) : iteratedDeriv 3 (p r) 0=(0,6*r) := by
    rw [components_jet _ (hs r)]
    apply Prod.ext <;> norm_num [p,iteratedDeriv_fun_id,iteratedDeriv_const_mul_field,iteratedDeriv_pow,Nat.descFactorial,mul_comm]
  have H2 (r : ℝ) := iteratedDeriv_vcomp_two (f:=p r) (g:=u) (x:=0)
    ((h0 r).symm ▸ hu.of_le (by decide)) ((hs r).contDiffAt.of_le (by decide))
  have H3 (r : ℝ) := iteratedDeriv_vcomp_three (f:=p r) (g:=u) (x:=0)
    ((h0 r).symm ▸ hu) ((hs r).contDiffAt.of_le (by decide))
  have hF (r : ℝ) : HasDerivAt (u ∘ p r) (fderiv ℝ u 0 (1,0)) 0 := by
    have hu' : DifferentiableAt ℝ u (p r 0) := (h0 r).symm ▸ hu.differentiableAt (by decide)
    simpa only [h0,h1] using hu'.hasFDerivAt.comp_hasDerivAt 0 ((hs r).differentiable (by simp) 0).hasDerivAt
  have hr : HasDerivAt (fun r : ℝ => u (0,r)) (fderiv ℝ u 0 (0,1)) 0 :=
    (hu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id 0))
  have ep : (fun q : ℝ => u (q,q^3)) = u ∘ p 1 := by funext q; simp [p]
  have eg : (fun q : ℝ => u (q,0)) = u ∘ p 0 := by funext q; simp [p]
  dsimp only
  rw [ep,eg,(hF 1).deriv,(hF 0).deriv,H2,H2,H3,H3,hr.deriv]
  simp only [h0,h1,h2,h3,mul_zero,Prod.mk_zero_zero,map_zero,add_zero,mul_one,
    show ((0,6):ℝ × ℝ)=(6:ℝ) • (0,1) by norm_num,map_smul,smul_eq_mul]
  constructor
  · trivial
  constructor
  · trivial
  · ring

end Petersen
