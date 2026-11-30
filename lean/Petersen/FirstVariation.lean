import Petersen.Statement
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring

/-! # First variation on an adapted coordinate plane (Lemma 3.1)

On a flat totally geodesic torus the parallel coordinate fields have
vanishing ambient covariant derivatives in its tangent directions. In those
coordinates the Christoffel products contribute only at order two. -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen

def vary (G h : ChartTensor) (s : ℝ) : ChartTensor :=
  fun x U V => G x U V + s * h x U V

def SmoothComponents (G : ChartTensor) : Prop :=
  ∀ U V, ContDiff ℝ ∞ (fun x => G x U V)

private theorem direction_vary {f g : E₄ → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (s : ℝ) (X : E₄) :
    direction X (fun x => f x + s * g x) = fun x => direction X f x + s * direction X g x := by
  funext x
  simp [direction, fderiv_fun_add (hf x) ((hg x).const_mul s), fderiv_const_mul (hg x)]

private theorem direction_smooth {f : E₄ → ℝ} (hf : ContDiff ℝ ∞ f) (X : E₄) :
    ContDiff ℝ ∞ (direction X f) :=
  (hf.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem direction₂_vary {f g : E₄ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (s : ℝ) (X Y : E₄) :
    direction X (direction Y fun x => f x + s * g x) =
      fun x => direction X (direction Y f) x + s * direction X (direction Y g) x := by
  rw [direction_vary (hf.differentiable (by simp)) (hg.differentiable (by simp))]
  exact direction_vary ((direction_smooth hf _).differentiable (by simp))
    ((direction_smooth hg _).differentiable (by simp)) _ _

private theorem principal_vary {G h : ChartTensor} (hg : SmoothComponents G)
    (hh : SmoothComponents h) (s : ℝ) (x X Y : E₄) :
    principalCurvature (vary G h s) x X Y =
      principalCurvature G x X Y + s * principalCurvature h x X Y := by
  simp only [principalCurvature, vary, direction₂_vary (hg _ _) (hh _ _)]
  ring

private theorem christoffel_vary {G h : ChartTensor} (hg : SmoothComponents G)
    (hh : SmoothComponents h) (s : ℝ) (x X Y Z : E₄) :
    christoffel (vary G h s) x X Y Z = christoffel G x X Y Z + s * christoffel h x X Y Z := by
  simp only [christoffel, vary, direction_vary ((hg _ _).differentiable (by simp))
    ((hh _ _).differentiable (by simp))]
  ring

private theorem inv_entry_continuous {G h : ChartTensor} (x : E₄)
    (hn : (metricMatrix G x).det ≠ 0) (i j : FrameIndex) :
    ContinuousAt (fun s => (metricMatrix (vary G h s) x)⁻¹ i j) 0 := by
  let M (s : ℝ) := metricMatrix (vary G h s) x
  have hc : Continuous M := continuous_matrix (fun _ _ => continuous_const.add
    (continuous_id.mul continuous_const))
  have hz : M 0 = metricMatrix G x := by ext; simp [M, metricMatrix, vary]
  have hi : ContinuousAt Inv.inv (M 0) := continuousAt_matrix_inv _
    (by rw [hz, Ring.inverse_eq_inv']; exact continuousAt_inv₀ hn)
  exact (continuous_apply j).continuousAt.comp
    ((continuous_apply i).continuousAt.comp (hi.comp hc.continuousAt))

private theorem quadratic_deriv {a : ℝ → ℝ} (ha : ContinuousAt a 0) (c : ℝ) :
    HasDerivAt (fun s => a s * (s ^ 2 * c)) 0 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have ht : Tendsto (fun s => a s * (s * c)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((ha.mul (continuousAt_id.mul (continuousAt_const (y := c)))).tendsto
      |>.mono_left nhdsWithin_le_nhds)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ≠ 0 := hs
  simp [smul_eq_mul]
  field_simp

/-- Coordinate first-variation formula. The three vanishing symbols are
the coordinate expressions of ∇ₓX = ∇ₓY = ∇ᵧY = 0 at the plane. -/
theorem curvature_first_variation {G h : ChartTensor} (hg : SmoothComponents G)
    (hh : SmoothComponents h) (x X Y : E₄) (hn : (metricMatrix G x).det ≠ 0)
    (hxy : ∀ Z, christoffel G x X Y Z = 0)
    (hxx : ∀ Z, christoffel G x X X Z = 0)
    (hyy : ∀ Z, christoffel G x Y Y Z = 0) :
    HasDerivAt (fun s => coordinateCurvature (vary G h s) x X Y)
      (principalCurvature h x X Y) 0 := by
  let Γ := christoffel h x
  let c (i j : FrameIndex) := Γ X Y (coordBasis i) * Γ X Y (coordBasis j) -
      Γ X X (coordBasis i) * Γ Y Y (coordBasis j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      quadratic_deriv (inv_entry_continuous (h := h) x hn i j) (c i j)
  have hlin := (hasDerivAt_const (0:ℝ) (principalCurvature G x X Y)).add
    ((hasDerivAt_id 0).mul_const (principalCurvature h x X Y))
  convert hlin.add hsum using 1
  · funext s
    simp only [coordinateCurvature, principal_vary hg hh, id_eq, christoffel_vary hg hh,
      hxy, hxx, hyy, zero_add, c, Γ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp

end Petersen
