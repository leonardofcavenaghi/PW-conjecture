import Petersen.LocalComparison

/-! # Curvature along a fixed plane of a reflection

This is the local-coordinate argument for the totally geodesic flat tori
in Sections 2 and 5. In reflection-adapted coordinates the torus lies in
the fixed subspace. Its tangential metric entries are constant.
-/

noncomputable section
namespace Petersen.FlatCoordinates

open LocalComparison Set
open scoped ContDiff
abbrev MetricField := E₄ → E₄ →L[ℝ] E₄ →L[ℝ] ℝ

def tensor (G : MetricField) : ChartTensor := fun x U V => G x U V

def fixed (R : E₄ →L[ℝ] E₄) : Submodule ℝ E₄ := (R - ContinuousLinearMap.id ℝ E₄).ker

theorem mem_fixed {R : E₄ →L[ℝ] E₄} {x : E₄} : x ∈ fixed R ↔ R x = x := by
  change R x - x = 0 ↔ _
  exact sub_eq_zero

def evenPart (R : E₄ →L[ℝ] E₄) (Z : E₄) := (1/2 : ℝ) • (Z + R Z)

theorem evenPart_fixed (R : E₄ →L[ℝ] E₄) (hR : ∀ x, R (R x) = x) (Z : E₄) :
    evenPart R Z ∈ fixed R := by
  apply mem_fixed.mpr
  simp [evenPart, hR, add_comm]

/-- Constant restriction on two tangent vectors, in affine coordinates on
the fixed plane. The values can depend on the two vectors. -/
def ParallelRestriction (T : Submodule ℝ E₄) (h : ChartTensor) : Prop :=
  ∀ X ∈ T, ∀ Y ∈ T, ∀ x ∈ T, h x X Y = h 0 X Y

private theorem dir_const {T : Submodule ℝ E₄} {f : E₄ → ℝ} (hf : Differentiable ℝ f) {c : ℝ}
    (hc : ∀ z ∈ T, f z = c) {x U : E₄} (hx : x ∈ T) (hu : U ∈ T) : direction U f x = 0 := by
  have h := tangential_derivative_zero (T := T) isOpen_univ (hf.sub (differentiable_const c))
    (fun y _ hy => sub_eq_zero.mpr (hc y hy)) (mem_univ x) hx hu
  change fderiv ℝ (fun y => f y - c) x U = 0 at h
  rwa [fderiv_sub_const] at h

/-- Any smooth tangential perturbation with constant tangential entries has
zero intrinsic linearized curvature. -/
theorem principal_zero {T : Submodule ℝ E₄} {h : ChartTensor} (hs : SmoothComponents h)
    (hp : ParallelRestriction T h) {x X Y : E₄} (hx : x ∈ T) (hX : X ∈ T) (hY : Y ∈ T) :
    principalCurvature h x X Y = 0 := by
  have h₂ (U V A B : E₄) (hU : U ∈ T) (hV : V ∈ T) (hA : A ∈ T) (hB : B ∈ T) :
      direction U (direction V fun y => h y A B) x = 0 := by
    apply dir_const (c := 0) _ _ hx hU
    · exact (((hs A B).contDiff_fderiv_apply (m := ∞) (by simp)).comp
        (contDiff_id.prodMk (contDiff_const (c := V)))).differentiable (by simp)
    · intro y hy
      exact dir_const ((hs A B).differentiable (by simp)) (hp A hA B hB) hy hV
  simp [principalCurvature, h₂ X Y X Y hX hY hX hY, h₂ X X Y Y hX hX hY hY, h₂ Y Y X X hY hY hX hX]

/-- Reflection kills all ambient Christoffel symbols with two fixed tangent
arguments when the tangential restriction is constant. -/
theorem christoffel_zero {G : MetricField} (hs : SmoothComponents (tensor G))
    {R : E₄ →L[ℝ] E₄} (hR : ∀ z, R (R z) = z)
    (hi : ∀ z U V, G (R z) (R U) (R V) = G z U V)
    (hp : ParallelRestriction (fixed R) (tensor G)) {x X Y : E₄}
    (hx : x ∈ fixed R) (hX : X ∈ fixed R) (hY : Y ∈ fixed R) (Z : E₄) :
    christoffel (tensor G) x X Y Z = 0 := by
  have he := evenPart_fixed R hR Z
  have hm (A : E₄) (hA : A ∈ fixed R) (y : E₄) (hy : y ∈ fixed R) :
      G y A (R Z) = G y A Z := by simpa only [mem_fixed.mp hA, mem_fixed.mp hy] using hi y A Z
  have hm' (A : E₄) (hA : A ∈ fixed R) (y : E₄) (hy : y ∈ fixed R) :
      G y A (evenPart R Z) = G y A Z := by
    simp [evenPart, hm A hA y hy]; ring
  have hd (A U : E₄) (hA : A ∈ fixed R) (hU : U ∈ fixed R) :
      direction U (fun y => G y A Z) x = 0 := by
    apply dir_const (c := G 0 A (evenPart R Z)) ((hs A Z).differentiable (by simp)) _ hx hU
    intro y hy
    exact (hm' A hA y hy).symm.trans (hp A hA _ he y hy)
  let f := fun y => G y X Y
  have hf : Differentiable ℝ f := (hs X Y).differentiable (by simp)
  have hfR : f ∘ R = f := funext fun y => by
    simpa only [Function.comp_apply, f, mem_fixed.mp hX, mem_fixed.mp hY] using hi y X Y
  have heq := (hf (R x)).hasFDerivAt.comp x R.hasFDerivAt
  rw [hfR, mem_fixed.mp hx] at heq
  have hdz : fderiv ℝ f x Z = fderiv ℝ f x (R Z) := congrArg (fun d : E₄ →L[ℝ] ℝ => d Z) heq.fderiv
  have hez := dir_const hf (hp X hX Y hY) hx he
  change fderiv ℝ f x (evenPart R Z) = 0 at hez
  simp only [evenPart, map_smul, map_add, smul_eq_mul, ← hdz] at hez
  change (direction X (fun y => G y Y Z) x + direction Y (fun y => G y X Z) x - fderiv ℝ f x Z) / 2 = 0
  rw [hd Y X hY hX, hd X Y hX hY]
  linarith

theorem curvature_zero {G : MetricField} (hs : SmoothComponents (tensor G))
    {R : E₄ →L[ℝ] E₄} (hR : ∀ z, R (R z) = z)
    (hi : ∀ z U V, G (R z) (R U) (R V) = G z U V)
    (hp : ParallelRestriction (fixed R) (tensor G)) {x X Y : E₄}
    (hx : x ∈ fixed R) (hX : X ∈ fixed R) (hY : Y ∈ fixed R) :
    coordinateCurvature (tensor G) x X Y = 0 := by
  simp [coordinateCurvature, principal_zero hs hp hx hX hY,
    christoffel_zero hs hR hi hp hx hX hY, christoffel_zero hs hR hi hp hx hX hX,
    christoffel_zero hs hR hi hp hx hY hY]

end Petersen.FlatCoordinates
