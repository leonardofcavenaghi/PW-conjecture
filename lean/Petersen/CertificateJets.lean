import Petersen.Statement
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Cast

/-! # Taylor coefficients of the curvature formula

Appendix A.2 computes products of the inverse metric and Christoffel symbols
by convolution in the perturbation parameter. Here the coefficients are
factorial-normalized derivatives at zero of the actual smooth inputs.
-/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen.Certificate

/-- Scalar functions smooth at the unperturbed parameter. -/
def smoothAtZero : Subring (ℝ → ℝ) where
  carrier := {f | ContDiffAt ℝ ∞ f 0}
  zero_mem' := (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (0:ℝ)) 0)
  one_mem' := (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (1:ℝ)) 0)
  add_mem' := by
    intro f g hf hg
    exact (show ContDiffAt ℝ ∞ f 0 from hf).add (show ContDiffAt ℝ ∞ g 0 from hg)
  mul_mem' := by
    intro f g hf hg
    exact (show ContDiffAt ℝ ∞ f 0 from hf).mul (show ContDiffAt ℝ ∞ g 0 from hg)
  neg_mem' := by
    intro f hf
    exact (show ContDiffAt ℝ ∞ f 0 from hf).neg

private theorem smooth (f : smoothAtZero) (n : ℕ) : ContDiffAt ℝ n f.val 0 :=
  (show ContDiffAt ℝ ∞ f.val 0 from f.property).of_le (mod_cast le_top)

/-- Formal Taylor series, including for smooth functions without a convergent Taylor expansion. -/
def taylor : smoothAtZero →+* PowerSeries ℝ where
  toFun f := PowerSeries.mk fun n => iteratedDeriv n f.val 0 / n.factorial
  map_zero' := by
    ext n
    change PowerSeries.coeff n (PowerSeries.mk _) = _
    rw [PowerSeries.coeff_mk, map_zero]
    change iteratedDeriv n (0 : ℝ → ℝ) 0 / _ = _
    simp [iteratedDeriv_const_zero]
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    change iteratedDeriv n (fun _ : ℝ => (1:ℝ)) 0 / _ = _
    cases n <;> simp [iteratedDeriv_const]
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]
    change iteratedDeriv n (f.val + g.val) 0 / _ = _
    rw [iteratedDeriv_add (smooth f n) (smooth g n), add_div]
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    change iteratedDeriv n (f.val * g.val) 0 / _ = _
    rw [iteratedDeriv_mul (smooth f n) (smooth g n),
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.cast_choose ℝ (by simpa using hi : i ≤ n)]
    field_simp

@[simp] theorem taylor_coeff (f : smoothAtZero) (n : ℕ) :
    PowerSeries.coeff n (taylor f) = iteratedDeriv n f.val 0 / n.factorial :=
  by simp [taylor]

/-- Ingredients of the coordinate sectional curvature at a fixed point and plane.
The principal part is linear in second spatial derivatives of the metric. -/
structure CurvatureData (A : Type*) where
  principal : A
  inv : FrameIndex → FrameIndex → A
  xy : FrameIndex → A
  xx : FrameIndex → A
  yy : FrameIndex → A

namespace CurvatureData

def map {A B : Type*} (D : CurvatureData A) (f : A → B) : CurvatureData B :=
  ⟨f D.principal, fun i j => f (D.inv i j), fun i => f (D.xy i),
    fun i => f (D.xx i), fun i => f (D.yy i)⟩

def curvature {A : Type*} [CommRing A] (D : CurvatureData A) : A :=
  D.principal + ∑ i, ∑ j, D.inv i j * (D.xy i * D.xy j - D.xx i * D.yy j)

theorem map_curvature {A B : Type*} [CommRing A] [CommRing B]
    (D : CurvatureData A) (f : A →+* B) :
    f D.curvature = (D.map f).curvature := by simp [curvature, map]

/-- Coefficient returned by the threefold convolution in Appendix A.2. -/
def curvatureCoefficient (D : CurvatureData (PowerSeries ℝ)) (n : ℕ) : ℝ :=
  let coeff := fun (k : ℕ) (f : PowerSeries ℝ) => PowerSeries.coeff k f
  coeff n D.principal + ∑ i, ∑ j, ∑ a ∈ Finset.antidiagonal n,
    (coeff a.1 (D.inv i j) * (∑ b ∈ Finset.antidiagonal a.2,
       (coeff b.1 (D.xy i) * coeff b.2 (D.xy j) -
        coeff b.1 (D.xx i) * coeff b.2 (D.yy j))))

theorem coeff_curvature (D : CurvatureData (PowerSeries ℝ)) (n : ℕ) :
    PowerSeries.coeff n D.curvature = D.curvatureCoefficient n := by
  simp [curvature, curvatureCoefficient, PowerSeries.coeff_mul, Finset.sum_sub_distrib]

end CurvatureData

/-- Smoothness of the quantities differentiated in the parameter at a fixed plane. -/
structure SmoothCurvatureInputs (G : ℝ → ChartTensor) (x X Y : E₄) : Prop where
  principal : ContDiffAt ℝ ∞ (fun s => principalCurvature (G s) x X Y) 0
  inv : ∀ i j, ContDiffAt ℝ ∞ (fun s => (metricMatrix (G s) x)⁻¹ i j) 0
  xy : ∀ i, ContDiffAt ℝ ∞ (fun s => christoffel (G s) x X Y (coordBasis i)) 0
  xx : ∀ i, ContDiffAt ℝ ∞ (fun s => christoffel (G s) x X X (coordBasis i)) 0
  yy : ∀ i, ContDiffAt ℝ ∞ (fun s => christoffel (G s) x Y Y (coordBasis i)) 0

def smoothData {G : ℝ → ChartTensor} {x X Y : E₄} (h : SmoothCurvatureInputs G x X Y) :
    CurvatureData smoothAtZero :=
  ⟨⟨_, h.principal⟩, fun i j => ⟨_, h.inv i j⟩, fun i => ⟨_, h.xy i⟩,
    fun i => ⟨_, h.xx i⟩, fun i => ⟨_, h.yy i⟩⟩

/-- Actual normalized parameter derivatives of the coordinate curvature are given
by the finite convolution of the corresponding metric and Christoffel jets. -/
theorem coordinateCurvature_coeff {G : ℝ → ChartTensor} {x X Y : E₄}
    (h : SmoothCurvatureInputs G x X Y) (n : ℕ) :
    iteratedDeriv n (fun s => coordinateCurvature (G s) x X Y) 0 / n.factorial =
      ((smoothData h).map taylor).curvatureCoefficient n := by
  have hv : (smoothData h).curvature.val = fun s => coordinateCurvature (G s) x X Y := by
    funext s
    simp [CurvatureData.curvature, smoothData, coordinateCurvature]
  rw [← hv, ← taylor_coeff, CurvatureData.map_curvature, CurvatureData.coeff_curvature]

/-- Equality on a neighborhood of zero suffices to compare all Taylor coefficients. -/
theorem taylor_congr {f g : smoothAtZero} (h : f.val =ᶠ[𝓝 0] g.val) : taylor f = taylor g := by
  ext n
  simp only [taylor_coeff, h.iteratedDeriv_eq n]

section MatrixCoefficients

variable {ι κ ν : Type*} [Fintype κ]

/-- Coefficient of each entry of a power-series matrix. -/
def matrixCoeff (n : ℕ) (A : Matrix ι κ (PowerSeries ℝ)) : Matrix ι κ ℝ :=
  A.map (PowerSeries.coeff n)

theorem matrixCoeff_mul (A : Matrix ι κ (PowerSeries ℝ)) (B : Matrix κ ν (PowerSeries ℝ))
    (n : ℕ) :
    matrixCoeff n (A*B) =
      ∑ p ∈ Finset.antidiagonal n, matrixCoeff p.1 A * matrixCoeff p.2 B := by
  ext i j
  simp only [matrixCoeff, Matrix.map_apply, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul,
    Matrix.sum_apply]
  exact Finset.sum_comm

variable [Fintype ι] [DecidableEq ι]

/-- The inverse recurrence used twice in the appendix, first on the vertical
block and then on the assembled metric at the center of the chart. -/
theorem inverse_coefficient (A T : Matrix ι ι (PowerSeries ℝ)) (hinv : A*T = 1)
    (hunit : IsUnit (matrixCoeff 0 A).det) (n : ℕ) :
    matrixCoeff (n+1) T = -(matrixCoeff 0 A)⁻¹ *
      ∑ p ∈ Finset.antidiagonal n, matrixCoeff (p.1+1) A * matrixCoeff p.2 T := by
  have hz : matrixCoeff (n+1) (1 : Matrix ι ι (PowerSeries ℝ)) = 0 := by
    ext i j
    by_cases h : i = j <;> simp [matrixCoeff, h, PowerSeries.coeff_one]
  have ht := congrArg (matrixCoeff (n+1)) hinv
  rw [matrixCoeff_mul, Finset.Nat.sum_antidiagonal_succ, hz] at ht
  have hlinear := eq_neg_of_add_eq_zero_left ht
  calc
    _ = (matrixCoeff 0 A)⁻¹ * (matrixCoeff 0 A * matrixCoeff (n+1) T) :=
      ((matrixCoeff 0 A).nonsing_inv_mul_cancel_left _ hunit).symm
    _ = _ := by rw [hlinear, mul_neg, neg_mul]

/-- Matrices inverse for small parameters have inverse Taylor series, even
when the families may lose invertibility elsewhere. -/
theorem taylor_matrix_inverse (A T : Matrix ι ι smoothAtZero)
    (h : ∀ i j, ((A*T) i j).val =ᶠ[𝓝 0] ((1 : Matrix ι ι smoothAtZero) i j).val) :
    taylor.mapMatrix A * taylor.mapMatrix T = 1 := by
  rw [← map_mul, ← taylor.mapMatrix.map_one]
  apply Matrix.ext
  intro i j
  exact taylor_congr (h i j)

end MatrixCoefficients

end Petersen.Certificate
