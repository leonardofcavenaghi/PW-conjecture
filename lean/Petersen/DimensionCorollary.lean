import Petersen.Sectional
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # The fiber-dimension consequence of Theorem 1.1 -/

noncomputable section
open Manifold
open scoped ContDiff
namespace Petersen

theorem projection_smooth : ContMDiff totalModel (𝓡 2) ∞ (@Prod.fst Sphere₂ Sphere₂) :=
  contMDiff_fst

theorem projection_onto : Function.Surjective (@Prod.fst Sphere₂ Sphere₂) :=
  fun p => ⟨(p,p),rfl⟩

/-- Each fiber as a point set has its usual global sphere parametrization. -/
def projectionFiber (p : Sphere₂) : {x : Total // x.1=p} ≃ₜ Sphere₂ where
  toFun x := x.val.2
  invFun y := ⟨(p,y),rfl⟩
  left_inv x := Subtype.ext (Prod.ext x.property.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

theorem fiber_inclusion_smooth (p : Sphere₂) :
    ContMDiff (𝓡 2) totalModel ∞ (fun y : Sphere₂ => (p,y)) := contMDiff_const.prodMk contMDiff_id

theorem fiber_inclusion_differential (p y : Sphere₂) (v : TangentSpace (𝓡 2) y) :
    mfderiv (𝓡 2) totalModel (fun q : Sphere₂ => (p,q)) y v =
      ((fiberTangentEquiv (p,y)).symm v).val := by rw [mfderiv_prod_right]; rfl

/-- For any smooth positive-definite metric the first projection has a unique
horizontal lift of every base tangent vector. Thus its horizontal isometry
condition applies to an entire copy of the tangent space of the base. -/
theorem unique_horizontal_lift (g : TotalMetric) (p : Total) (v : TangentSpace (𝓡 2) p.1) :
    ∃! X : TangentSpace totalModel p, Horizontal g p X ∧ projDifferential p X=v := by
  letI : FiniteDimensional ℝ (TangentSpace totalModel p) := inferInstanceAs (FiniteDimensional ℝ E₄)
  let L := projDifferential p
  let B : LinearMap.BilinForm ℝ (TangentSpace totalModel p) := (g.inner p).toLinearMap₁₂
  let K := L.ker
  have hB : B.IsRefl := fun x y h => (g.symm p y x).trans h
  have hND : (B.restrict K).Nondegenerate := by
    constructor <;> intro x h <;> by_contra! hne <;>
      exact (g.pos p x.val (fun he => hne (Subtype.ext he))).ne' (h x)
  have hcomp := B.isCompl_orthogonal_of_restrict_nondegenerate hB hND
  obtain ⟨U,V,hU,hV,hUV⟩ := Submodule.codisjoint_iff_exists_add_eq.mp hcomp.codisjoint ((v,0):TangentSpace totalModel p)
  have hhor : Horizontal g p V := fun w hw => (g.symm p V w).trans (hV w hw)
  have hv : L V=v := by
    have he := congrArg L hUV
    rw [map_add] at he
    simpa only [show L U=0 from hU,zero_add,show L (v,0)=v from projDifferential_apply _ _] using he
  refine ⟨V,⟨hhor,hv⟩,?_⟩
  intro X hX
  have he : L (X-V)=0 := by rw [map_sub,show L X=v from hX.2,hv,sub_self]
  have hz : g.inner p (X-V) (X-V)=0 := by
    rw [show g.inner p (X-V)=g.inner p X-g.inner p V from (g.inner p).map_sub X V,ContinuousLinearMap.sub_apply,hX.1 _ he,hhor _ he,sub_self]
  by_contra hn
  exact (g.pos p _ (sub_ne_zero.mpr hn)).ne' hz

/-- The projection in the manuscript has a closed total manifold. -/
theorem total_closed_manifold : IsCompact (Set.univ : Set Total) ∧ totalModel.Boundaryless :=
  ⟨isCompact_univ,inferInstance⟩

/-- The dimensional conclusion of Theorem 1.1 uses the very same metrics
and the very same first projection as the curvature assertion. -/
theorem fiber_dimension_counterexample_of_main (h : ProposedMainTheorem) :
    ∃ (g : TotalMetric) (b : BaseMetric), PositiveSectionalCurvature g ∧ ProjectionSubmersion g b ∧
      ∀ p : Total, Module.finrank ℝ (projDifferential p).ker=2 ∧
        Module.finrank ℝ (TangentSpace (𝓡 2) p.1)=2 ∧
        ¬ Module.finrank ℝ (projDifferential p).ker < Module.finrank ℝ (TangentSpace (𝓡 2) p.1) := by
  obtain ⟨g,b,hg,hb⟩ := h
  exact ⟨g,b,hg,hb,fun p => ⟨fiber_dimension p,base_dimension p.1,by rw [fiber_dimension,base_dimension]; decide⟩⟩

end Petersen
