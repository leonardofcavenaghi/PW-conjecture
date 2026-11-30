import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Basis.Prod

/-! # The proposed Theorem 1.1

The tangent metrics are smooth positive-definite sections of the actual
tangent bundles. For curvature we pull the metric back to the chart centred
at the point, then use the coordinate formula in Appendix A.2. The sign is
that of `g(R(X,Y)Y,X)`. Sectional curvature has this sign on independent
pairs because their squared area is positive.
-/

noncomputable section
open Manifold Bundle
open scoped ContDiff

namespace Petersen

abbrev Sphere₂ := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev Total := Sphere₂ × Sphere₂
abbrev E₂ := EuclideanSpace ℝ (Fin 2)
abbrev E₄ := E₂ × E₂
abbrev totalModel := (𝓡 2).prod (𝓡 2)
abbrev BaseMetric := ContMDiffRiemannianMetric (𝓡 2) ∞ E₂ (TangentSpace (𝓡 2) : Sphere₂ → Type)
abbrev TotalMetric := ContMDiffRiemannianMetric totalModel ∞ E₄ (TangentSpace totalModel : Total → Type)

/-- Coordinates of the metric in a *fixed* chart at `p`, evaluated at a
variable coordinate `x`. The derivatives below are taken inside that chart. -/
def chartMetric (g : TotalMetric) (p : Total) (x X Y : E₄) : ℝ :=
  let ψ := (extChartAt totalModel p).symm
  let dψ := mfderiv 𝓘(ℝ, E₄) totalModel ψ x
  g.inner (ψ x) (dψ X) (dψ Y)

def direction (X : E₄) (f : E₄ → ℝ) (x : E₄) : ℝ := fderiv ℝ f x X

abbrev FrameIndex := Fin 2 ⊕ Fin 2

def coordBasis : Module.Basis FrameIndex ℝ E₄ :=
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  b.prod b

/-- Christoffel symbols of the first kind, evaluated on constant coordinate vectors. -/
def christoffel (G : E₄ → E₄ → E₄ → ℝ) (x X Y Z : E₄) : ℝ :=
  (direction X (fun y => G y Y Z) x + direction Y (fun y => G y X Z) x -
    direction Z (fun y => G y X Y) x) / 2

abbrev ChartTensor := E₄ → E₄ → E₄ → ℝ

def metricMatrix (G : ChartTensor) (x : E₄) : Matrix FrameIndex FrameIndex ℝ :=
  Matrix.of fun i j => G x (coordBasis i) (coordBasis j)

/-- Terms linear in second derivatives of the metric. -/
def principalCurvature (G : ChartTensor) (x X Y : E₄) : ℝ :=
  direction X (direction Y fun y => G y X Y) x -
    (direction X (direction X fun y => G y Y Y) x +
     direction Y (direction Y fun y => G y X X) x) / 2

def coordinateCurvature (G : ChartTensor) (x X Y : E₄) : ℝ :=
  let inv := (metricMatrix G x)⁻¹
  let Γ := christoffel G x
  principalCurvature G x X Y +
    ∑ i, ∑ j, inv i j * (Γ X Y (coordBasis i) * Γ X Y (coordBasis j) -
      Γ X X (coordBasis i) * Γ Y Y (coordBasis j))

/-- Unnormalized sectional curvature of the plane spanned by two coordinate vectors. -/
def curvatureNumerator (g : TotalMetric) (p : Total) (X Y : E₄) : ℝ :=
  coordinateCurvature (chartMetric g p) (extChartAt totalModel p p) X Y

def PositiveSectionalCurvature (g : TotalMetric) : Prop :=
  ∀ (p : Total) (X Y : E₄), LinearIndependent ℝ ![X, Y] → 0 < curvatureNumerator g p X Y

def projDifferential (p : Total) :=
  mfderiv totalModel (𝓡 2) (@Prod.fst Sphere₂ Sphere₂) p

def Horizontal (g : TotalMetric) (p : Total) (X : TangentSpace totalModel p) : Prop :=
  ∀ V, projDifferential p V = 0 → g.inner p X V = 0

/-- The differential of the first projection is onto and isometric on the
orthogonal complement of its kernel. The underlying projection is smooth. -/
def ProjectionSubmersion (g : TotalMetric) (b : BaseMetric) : Prop :=
  ∀ p : Total, Function.Surjective (projDifferential p) ∧
    ∀ X Y, Horizontal g p X → Horizontal g p Y →
      g.inner p X Y = b.inner p.1 (projDifferential p X) (projDifferential p Y)

theorem projDifferential_apply (p : Total) (X : TangentSpace totalModel p) :
    projDifferential p X = X.1 := by rw [projDifferential, mfderiv_fst]; rfl

theorem projDifferential_surjective (p : Total) : Function.Surjective (projDifferential p) :=
  fun v => ⟨(v, 0), projDifferential_apply p (v, 0)⟩

theorem base_dimension (p : Sphere₂) : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
  change Module.finrank ℝ E₂ = 2
  simp

/-- The vertical tangent space is canonically the second sphere tangent space. -/
def fiberTangentEquiv (p : Total) :
    (projDifferential p).ker ≃ₗ[ℝ] TangentSpace (𝓡 2) p.2 where
  toFun v := v.val.2
  invFun v := ⟨(0, v), projDifferential_apply p (0, v)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    apply Subtype.ext
    exact Prod.ext ((projDifferential_apply p v.val).symm.trans v.property).symm rfl
  right_inv _ := rfl

theorem fiber_dimension (p : Total) : Module.finrank ℝ (projDifferential p).ker = 2 :=
  (fiberTangentEquiv p).finrank_eq.trans (base_dimension p.2)

/-- The open formalization target. This definition makes no existence assumption. -/
def ProposedMainTheorem : Prop :=
  ∃ (g : TotalMetric) (b : BaseMetric), PositiveSectionalCurvature g ∧ ProjectionSubmersion g b

end Petersen
