import Petersen.LatitudeNeighborhood
import Petersen.BackgroundCurvatureTransport

/-! # Rotating the moving axis into the standard latitude slice -/

noncomputable section
open Matrix
open scoped Matrix
namespace Petersen.Background.LatitudeSlice

structure Axes where
  p : Vec
  b : Vec
  p_unit : lengthSq p = 1
  b_unit : lengthSq b = 1
  perp : p ⬝ᵥ b = 0

namespace Axes
def a (F : Axes) : Vec := F.b ⨯₃ F.p

theorem a_unit (F : Axes) : lengthSq F.a = 1 := by
  rw [a,lengthSq_cross,F.b_unit,F.p_unit,dotProduct_comm F.b _,F.perp]; norm_num

theorem cross_pa (F : Axes) : F.p ⨯₃ F.a = F.b := by
  simp [a,cross_cross_eq_smul_sub_smul',show F.p ⬝ᵥ F.p = 1 from F.p_unit,dotProduct_comm F.b F.p,F.perp]

theorem cross_ab (F : Axes) : F.a ⨯₃ F.b = F.p := by
  simp [a,cross_cross_eq_smul_sub_smul,show F.b ⬝ᵥ F.b = 1 from F.b_unit,F.perp]

def linear (F : Axes) : Vec →ₗ[ℝ] Vec where
  toFun x := x 0 • F.p + x 1 • F.a + x 2 • F.b
  map_add' x y := by simp [add_smul]; abel
  map_smul' x y := by simp [smul_add,smul_smul]

theorem preserves_dot (F : Axes) (x y : Vec) : linear F x ⬝ᵥ linear F y = x ⬝ᵥ y := by
  have hp : F.p ⬝ᵥ F.p = 1 := F.p_unit
  have ha : F.a ⬝ᵥ F.a = 1 := F.a_unit
  have hb : F.b ⬝ᵥ F.b = 1 := F.b_unit
  have hpa : F.p ⬝ᵥ F.a = 0 := dot_cross_self _ _
  have hba : F.b ⬝ᵥ F.a = 0 := dot_self_cross _ _
  simp [linear,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,hp,ha,hb,F.perp,
    hpa,hba,dotProduct_comm F.a F.p,dotProduct_comm F.a F.b,dotProduct_comm F.b F.p,
    show x ⬝ᵥ y = x 0*y 0+x 1*y 1+x 2*y 2 by simp [dotProduct,Fin.sum_univ_three]]
  ring

theorem linear_bijective (F : Axes) : Function.Bijective F.linear := by
  have hi : Function.Injective F.linear := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    apply dotProduct_self_eq_zero.mp
    rw [← F.preserves_dot,hv,zero_dotProduct]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

def rotation (F : Axes) : BackgroundCurvature.Orthogonal :=
  let A := (LinearEquiv.ofBijective F.linear F.linear_bijective)
  let L := Cheeger.coords.toLinearEquiv.trans (A.trans Cheeger.coords.symm.toLinearEquiv)
  L.isometryOfInner fun x y => by
    rw [Cheeger.inner_coords,Cheeger.inner_coords]
    change Cheeger.coords (Cheeger.coords.symm (F.linear (Cheeger.coords x))) ⬝ᵥ
      Cheeger.coords (Cheeger.coords.symm (F.linear (Cheeger.coords y))) = _
    rw [Cheeger.coords.apply_symm_apply,Cheeger.coords.apply_symm_apply,F.preserves_dot]

theorem ambient_rotation (F : Axes) (v : Vec) : BackgroundCurvature.ambientMap F.rotation v = F.linear v := by
  change Cheeger.coords (Cheeger.coords.symm (F.linear (Cheeger.coords (Cheeger.coords.symm v)))) = _
  simp

theorem preserves_cross (F : Axes) (x y : Vec) : F.linear (x ⨯₃ y) = F.linear x ⨯₃ F.linear y := by
  have hp := F.cross_pa
  have hb := F.cross_ab
  have ha : F.b ⨯₃ F.p = F.a := rfl
  have hpa : F.a ⨯₃ F.p = -F.b := (cross_anticomm ..).symm.trans (congrArg Neg.neg hp)
  have hab : F.b ⨯₃ F.a = -F.p := (cross_anticomm ..).symm.trans (congrArg Neg.neg hb)
  have hbp : F.p ⨯₃ F.b = -F.a := (cross_anticomm ..).symm.trans (congrArg Neg.neg ha)
  change (x ⨯₃ y) 0 • F.p + (x ⨯₃ y) 1 • F.a + (x ⨯₃ y) 2 • F.b =
    (x 0 • F.p + x 1 • F.a + x 2 • F.b) ⨯₃ (y 0 • F.p + y 1 • F.a + y 2 • F.b)
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,cross_self,hp,hb,hpa,hab,hbp,ha,
    smul_zero,zero_add,add_zero,smul_neg]
  change (x 1*y 2-x 2*y 1) • F.p + (x 2*y 0-x 0*y 2) • F.a + (x 0*y 1-x 1*y 0) • F.b = _
  module

/-- The latitude family in any oriented first-sphere frame. -/
theorem rotate_frame (F : Axes) (c s k l u v w : ℝ) :
    let A := -s • F.p + c • F.a
    let r := c • F.p+s • F.a
    let P := k • r + l • F.b
    let n := k • F.b-l • r
    let R := BackgroundCurvature.ambientTotal F.rotation
    R (point c s k l) = (F.p,P) ∧ R (first c s k l v) = (F.a,v • n) ∧
      R (second c s k l u w) = (u • F.b,A+w • n) := by
  dsimp only
  have he (x : Total) : BackgroundCurvature.ambientTotal F.rotation x = (F.linear x.1,F.linear x.2) :=
    Prod.ext (F.ambient_rotation _) (F.ambient_rotation _)
  simp only [he,point,first,second,map_smul,map_add,Prod.mk.injEq]
  simp [linear]
  exact ⟨by module,by module,by module⟩

end Axes
end Petersen.Background.LatitudeSlice
