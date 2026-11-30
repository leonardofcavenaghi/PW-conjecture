import Petersen.Statement
import Petersen.Schur
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-! # The Schur condition on the sphere tangent bundles

The model tangent coordinates are pairs of Euclidean two-vectors. Using
these coordinates at each point identifies the linear-algebra result in
Section 3 with the Riemannian submersion requirement in Theorem 1.1.
-/

noncomputable section
open Matrix
open scoped Manifold Matrix
namespace Petersen

abbrev Block := Matrix (Fin 2) (Fin 2) ℝ
abbrev Components := Fin 2 → ℝ

def components (X : E₂) : Components := fun i => X i

def splitComponents (X : E₄) := (components X.1, components X.2)

def sphereFrame (i : Fin 2) : E₂ := EuclideanSpace.basisFun (Fin 2) ℝ i

/-- Matrix entries of an arbitrary bilinear form in the model sphere frame. -/
def frameMatrix (F : E₂ →L[ℝ] E₂ →L[ℝ] ℝ) : Block :=
  Matrix.of fun i j => F (sphereFrame i) (sphereFrame j)

theorem frameMatrix_pair (F : E₂ →L[ℝ] E₂ →L[ℝ] ℝ) (X Y : E₂) :
    Schur.pair (frameMatrix F) (components X) (components Y) = F X Y := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have he := apply_eq_dotProduct_toMatrix₂_mulVec b.toBasis b.toBasis F.toLinearMap₁₂ X Y
  have hm : LinearMap.toMatrix₂ b.toBasis b.toBasis F.toLinearMap₁₂ = frameMatrix F := by
    ext; simp [LinearMap.toMatrix₂_apply, frameMatrix, sphereFrame, b]
  rw [hm] at he
  simpa only [Function.comp_def, RingHom.id_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    using he.symm

theorem submersion_of_schur (g : TotalMetric) (b : BaseMetric)
    (base : Sphere₂ → Block) (mixed vertical : Total → Block)
    (hbase : ∀ p (x y : TangentSpace (𝓡 2) p),
      b.inner p x y = Schur.pair (base p) (components x) (components y))
    (hmetric : ∀ p (X Y : TangentSpace totalModel p),
      g.inner p X Y = Schur.blockForm (Schur.upperBlock (base p.1) (mixed p) (vertical p))
        (mixed p) (vertical p) (splitComponents X) (splitComponents Y))
    (hsym : ∀ p, (vertical p).IsSymm) (hpos : ∀ p, Schur.StrictlyPositive (vertical p)) :
    ProjectionSubmersion g b := by
  intro p
  refine ⟨projDifferential_surjective p, ?_⟩
  have lift_eq (X : TangentSpace totalModel p) (hX : Horizontal g p X) :
      splitComponents X = Schur.horizontalLift (mixed p) (vertical p) (components X.1) := by
    apply (Schur.horizontal_iff _ _ _ (hsym p) (hpos p) _).mp
    intro v
    have hv := hX (0, WithLp.toLp 2 v) (projDifferential_apply p _)
    rw [hmetric] at hv
    exact hv
  intro X Y hX hY
  rw [hmetric, hbase, projDifferential_apply, projDifferential_apply, lift_eq X hX, lift_eq Y hY]
  exact Schur.horizontal_isometry _ _ _ (hsym p) (hpos p).isUnit_det _ _

private abbrev leftIn := ContinuousLinearMap.inl ℝ E₂ E₂
private abbrev rightIn := ContinuousLinearMap.inr ℝ E₂ E₂

theorem block_decomposition (G : E₄ →L[ℝ] E₄ →L[ℝ] ℝ) (hs : ∀ X Y, G X Y = G Y X)
    (X Y : E₄) :
    G X Y = Schur.blockForm (frameMatrix (G.bilinearComp leftIn leftIn))
      (frameMatrix (G.bilinearComp leftIn rightIn)) (frameMatrix (G.bilinearComp rightIn rightIn))
      (splitComponents X) (splitComponents Y) := by
  obtain ⟨x,u⟩ := X
  obtain ⟨y,v⟩ := Y
  simp only [Schur.blockForm, splitComponents, frameMatrix_pair, ContinuousLinearMap.bilinearComp_apply]
  have ex (w z : E₂) : (w,z) = leftIn w + rightIn z := by simp [leftIn, rightIn]
  conv_lhs => rw [ex x u, ex y v]
  simp only [map_add, ContinuousLinearMap.add_apply]
  rw [hs (rightIn u) (leftIn y)]
  ring

/-- Conversely the first-projection submersion property uniquely determines
the missing horizontal block from the three input blocks. -/
theorem schur_of_submersion (g : TotalMetric) (b : BaseMetric) (hproj : ProjectionSubmersion g b)
    (p : Total) (base B C : Block)
    (hb : ∀ (i j : Fin 2), b.inner p.1 (sphereFrame i) (sphereFrame j) = base i j)
    (hB : ∀ (i j : Fin 2), g.inner p (sphereFrame i, 0) (0, sphereFrame j) = B i j)
    (hC : ∀ (i j : Fin 2), g.inner p (0, sphereFrame i) (0, sphereFrame j) = C i j)
    (X Y : TangentSpace totalModel p) :
    g.inner p X Y = Schur.blockForm (Schur.upperBlock base B C) B C
      (splitComponents X) (splitComponents Y) := by
  let G : E₄ →L[ℝ] E₄ →L[ℝ] ℝ := g.inner p
  let F : E₂ →L[ℝ] E₂ →L[ℝ] ℝ := b.inner p.1
  let A := frameMatrix (G.bilinearComp leftIn leftIn)
  have h₀ : frameMatrix F = base := Matrix.ext hb
  have h₁ : frameMatrix (G.bilinearComp leftIn rightIn) = B := Matrix.ext hB
  have h₂ : frameMatrix (G.bilinearComp rightIn rightIn) = C := Matrix.ext hC
  have hs : C.IsSymm := Matrix.IsSymm.ext fun i j =>
    (hC j i).symm.trans ((g.symm _ _ _).trans (hC i j))
  have hc : Schur.StrictlyPositive C := by
    intro x hx
    rw [← h₂]
    let v := WithLp.toLp 2 x
    change 0 < Schur.pair _ (components v) (components v)
    rw [frameMatrix_pair]
    apply g.pos
    intro he
    exact hx (congrArg (fun z : E₄ => components z.2) he)
  have hblock (x y : E₄) : g.inner p x y = Schur.blockForm A B C (splitComponents x)
      (splitComponents y) := by
    simpa only [h₁, h₂] using block_decomposition G (g.symm p) x y
  let induced := A - B * C⁻¹ * B.transpose
  have hA : Schur.upperBlock induced B C = A := sub_add_cancel _ _
  let L (x : E₂) : E₄ := (x, WithLp.toLp 2 (Schur.horizontalLift B C (components x)).2)
  have hor (x : E₂) : Horizontal g p (L x) := by
    intro w hw
    have hz : w.1 = 0 := (projDifferential_apply p w).symm.trans hw
    rw [hblock, ← hA]
    change Schur.blockForm _ _ _ (Schur.horizontalLift B C (components x))
      (components w.1, components w.2) = 0
    rw [hz]
    exact Schur.horizontal_vertical induced B C hs hc.isUnit_det _ _
  have hpair (x y : E₂) :
      Schur.pair induced (components x) (components y) = Schur.pair base (components x) (components y) := by
    have he := (hproj p).2 _ _ (hor x) (hor y)
    rw [hblock, ← hA, projDifferential_apply, projDifferential_apply] at he
    change Schur.blockForm _ _ _ (Schur.horizontalLift B C (components x))
      (Schur.horizontalLift B C (components y)) = F x y at he
    rw [Schur.horizontal_isometry _ _ _ hs hc.isUnit_det, ← frameMatrix_pair, h₀] at he
    exact he
  have hind : induced = base := by
    ext i j
    have he := hpair (WithLp.toLp 2 (Pi.single i 1)) (WithLp.toLp 2 (Pi.single j 1))
    change Pi.single i 1 ⬝ᵥ induced *ᵥ Pi.single j 1 = Pi.single i 1 ⬝ᵥ base *ᵥ Pi.single j 1 at he
    simpa [Matrix.mulVec, single_one_dotProduct, dotProduct_single_one] using he
  rw [hblock, ← hA, hind]

end Petersen
