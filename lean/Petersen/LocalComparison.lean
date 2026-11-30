import Petersen.FirstVariation
import Petersen.CertificateJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Comparing the metric jets in Lemma 6.1

In coordinates in which the torus is a plane, the difference between the
first perturbation and the infinitesimal pullback is a sum of products
`K♭ ⊙ (ℓ − df)`. The second factor vanishes along the torus. The first
factor annihilates its tangent space there. All derivatives below are
ordinary derivatives on a chart, including the transverse ones.
-/

noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace Petersen.LocalComparison

abbrev Form := E₄ → E₄ → ℝ

def product (K η : Form) : ChartTensor :=
  fun x U V => (K x U * η x V + K x V * η x U) / 2

/-- Differentiating a restriction along a tangent direction uses only values
inside the subspace and inside the open coordinate domain. -/
theorem tangential_derivative_zero {T : Submodule ℝ E₄} {Ω : Set E₄} (hΩ : IsOpen Ω)
    {f : E₄ → ℝ} (hf : Differentiable ℝ f) (hz : ∀ z ∈ Ω, z ∈ T → f z = 0)
    {x U : E₄} (hx : x ∈ Ω) (hxt : x ∈ T) (hU : U ∈ T) :
    direction U f x = 0 := by
  let line := fun s : ℝ => x + s • U
  have hd : HasDerivAt line U 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const U).const_add x
  have hline : line 0 = x := by simp [line]
  have he : (f ∘ line) =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hd.continuousAt.eventually_mem (hline ▸ hΩ.mem_nhds hx)] with s hs
    exact hz _ hs (T.add_mem hxt (T.smul_mem s hU))
  have hc := (hf (line 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [direction, hline] using hc.deriv.symm.trans (he.deriv_eq.trans (deriv_const _ _))

private theorem direction_smooth {f : E₄ → ℝ} (hf : ContDiff ℝ ∞ f) (U : E₄) :
    ContDiff ℝ ∞ (direction U f) :=
  (hf.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)

theorem direction_comm {f : E₄ → ℝ} (hf : ContDiff ℝ ∞ f) (U V x : E₄) :
    direction U (direction V f) x = direction V (direction U f) x := by
  have hD := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have h₂ (A B : E₄) : direction A (direction B f) x = fderiv ℝ (fderiv ℝ f) x A B := by
    let eval := ContinuousLinearMap.apply ℝ ℝ B
    exact congrArg (fun d : E₄ →L[ℝ] ℝ => d A)
      ((eval.hasFDerivAt.comp x hD.hasFDerivAt).fderiv)
  rw [h₂, h₂]
  apply hf.contDiffAt.isSymmSndFDerivAt
  simp only [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))

/-- Jet conditions sufficient for the first-order comparison of the induced
metric, the second fundamental form, and the mixed curvature components. -/
structure VanishingJets (T : Submodule ℝ E₄) (Ω : Set E₄) (h : ChartTensor) : Prop where
  value : ∀ x ∈ Ω, x ∈ T → ∀ U V, h x U V = 0
  tangent_pair : ∀ x ∈ Ω, x ∈ T → ∀ U ∈ T, ∀ V ∈ T, ∀ N,
    direction N (fun y => h y U V) x = 0

/-- One gauge difference has the required full value and transverse
derivative properties. This explicitly differentiates both factors. -/
theorem product_vanishing {T : Submodule ℝ E₄} {Ω : Set E₄} {K η : Form}
    (hK : ∀ U, Differentiable ℝ (K · U)) (hη : ∀ V, Differentiable ℝ (η · V))
    (hKt : ∀ x ∈ Ω, x ∈ T → ∀ U ∈ T, K x U = 0)
    (hη₀ : ∀ x ∈ Ω, x ∈ T → ∀ V, η x V = 0) : VanishingJets T Ω (product K η) where
  value x hx ht U V := by simp [product, hη₀ x hx ht]
  tangent_pair x hx ht U hU V hV N := by
    have hprod (A : E₄) (hA : A ∈ T) (B : E₄) :
        HasFDerivAt (fun y => K y A * η y B) (0 : E₄ →L[ℝ] ℝ) x := by
      simpa [hKt x hx ht A hA, hη₀ x hx ht B] using
        ((hK A x).hasFDerivAt.mul (hη B x).hasFDerivAt)
    have hd := ((hprod U hU V).add (hprod V hV U)).mul_const (2:ℝ)⁻¹
    simpa [direction, product, div_eq_mul_inv] using congrArg (fun d : E₄ →L[ℝ] ℝ => d N) hd.fderiv

theorem VanishingJets.christoffel_zero {T : Submodule ℝ E₄} {Ω : Set E₄} {h : ChartTensor}
    (hj : VanishingJets T Ω h) (hs : SmoothComponents h) (hΩ : IsOpen Ω)
    {x X Y : E₄} (hx : x ∈ Ω) (ht : x ∈ T) (hX : X ∈ T) (hY : Y ∈ T) (N : E₄) :
    christoffel h x X Y N = 0 := by
  have hd (A B U : E₄) (hu : U ∈ T) : direction U (fun y => h y A B) x = 0 :=
    tangential_derivative_zero hΩ ((hs A B).differentiable (by simp))
      (fun y hy hyt => hj.value y hy hyt A B) hx ht hu
  simp [christoffel, hd _ _ X hX, hd _ _ Y hY, hj.tangent_pair x hx ht X hX Y hY N]

/-- The second-spatial-derivative part of R(X,Y)W paired with Z. -/
def principalMixed (h : ChartTensor) (x X Y Z W : E₄) : ℝ :=
  (direction Y (direction Z fun y => h y X W) x +
   direction X (direction W fun y => h y Y Z) x -
   direction Y (direction W fun y => h y X Z) x -
   direction X (direction Z fun y => h y Y W) x) / 2

/-- Three tangent arguments and a free fourth argument suffice. These
components give the curvature's linear term in the plane graph variables. -/
theorem VanishingJets.mixed_zero {T : Submodule ℝ E₄} {Ω : Set E₄} {h : ChartTensor}
    (hj : VanishingJets T Ω h) (hs : SmoothComponents h) (hΩ : IsOpen Ω)
    {x X Y Z : E₄} (hx : x ∈ Ω) (ht : x ∈ T) (hX : X ∈ T) (hY : Y ∈ T) (hZ : Z ∈ T)
    (N : E₄) : principalMixed h x X Y Z N = 0 := by
  have hd (A B U V : E₄) (hU : U ∈ T) (hV : V ∈ T) :
      direction U (direction V fun y => h y A B) x = 0 :=
    tangential_derivative_zero hΩ ((direction_smooth (hs A B) V).differentiable (by simp))
      (fun _ hq hqt => tangential_derivative_zero hΩ ((hs A B).differentiable (by simp))
        (fun y hy hyt => hj.value y hy hyt A B) hq hqt hV) hx ht hU
  have hN (A B U : E₄) (hA : A ∈ T) (hB : B ∈ T) (hU : U ∈ T) :
      direction U (direction N fun y => h y A B) x = 0 :=
    tangential_derivative_zero hΩ ((direction_smooth (hs A B) N).differentiable (by simp))
      (fun q hq hqt => hj.tangent_pair q hq hqt A hA B hB N) hx ht hU
  simp only [principalMixed, hd X N Y Z hY hZ, hd Y N X Z hX hZ, hN Y Z X hY hZ hX,
    hN X Z Y hX hZ hY, add_zero, sub_zero, zero_div]

section Taylor

open Certificate PowerSeries

/-- In a parallel torus frame the quadratic curvature correction depends on
the first Christoffel variation and the background inverse metric. -/
theorem quadratic_at_parallel_frame (D : CurvatureData (PowerSeries ℝ))
    (hxy : ∀ i, coeff 0 (D.xy i) = 0) (hxx : ∀ i, coeff 0 (D.xx i) = 0)
    (hyy : ∀ i, coeff 0 (D.yy i) = 0) :
    D.curvatureCoefficient 2 = coeff 2 D.principal +
      ∑ i, ∑ j, coeff 0 (D.inv i j) * (coeff 1 (D.xy i) * coeff 1 (D.xy j) -
        coeff 1 (D.xx i) * coeff 1 (D.yy j)) := by
  simp [CurvatureData.curvatureCoefficient, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, hxy, hxx, hyy]

/-- Two perturbations with matching first Christoffel variations have the
same quadratic correction to their principal parts, as used in Lemma 6.1. -/
theorem compare_quadratic (D E : CurvatureData (PowerSeries ℝ))
    (hpar : ∀ i, coeff 0 (D.xy i) = 0 ∧ coeff 0 (D.xx i) = 0 ∧ coeff 0 (D.yy i) = 0)
    (hpar' : ∀ i, coeff 0 (E.xy i) = 0 ∧ coeff 0 (E.xx i) = 0 ∧ coeff 0 (E.yy i) = 0)
    (hinv : ∀ i j, coeff 0 (D.inv i j) = coeff 0 (E.inv i j))
    (hxy : ∀ i, coeff 1 (D.xy i) = coeff 1 (E.xy i))
    (hxx : ∀ i, coeff 1 (D.xx i) = coeff 1 (E.xx i))
    (hyy : ∀ i, coeff 1 (D.yy i) = coeff 1 (E.yy i)) :
    D.curvatureCoefficient 2 - E.curvatureCoefficient 2 = coeff 2 D.principal - coeff 2 E.principal := by
  rw [quadratic_at_parallel_frame D (fun i => (hpar i).1) (fun i => (hpar i).2.1) (fun i => (hpar i).2.2),
    quadratic_at_parallel_frame E (fun i => (hpar' i).1) (fun i => (hpar' i).2.1) (fun i => (hpar' i).2.2)]
  simp only [hinv, hxy, hxx, hyy, add_sub_add_right_eq_sub]

end Taylor
end Petersen.LocalComparison
