import Petersen.CertificateDiagonalChart
import Petersen.LatitudeRotation

/-! # The actual rotations realizing the two normalized diagonal tensors -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Matrix MetricFamily Perturbation BackgroundCurvature
open scoped Matrix

def DiagonalAxis.amplitudes : DiagonalAxis → Amplitudes
  | .A => ⟨1,0,0,0⟩
  | .B => ⟨0,1,0,0⟩

def DiagonalAxis.axes : DiagonalAxis → Background.LatitudeSlice.Axes
  | .A => ⟨ey,ex,by norm_num [Background.lengthSq],by norm_num [Background.lengthSq],by norm_num⟩
  | .B => ⟨ez,ey,by norm_num [Background.lengthSq],by norm_num [Background.lengthSq],by norm_num⟩

def DiagonalAxis.target : DiagonalAxis → Background.Vec
  | .A => ex
  | .B => ey

theorem diagonal_axis_image (a : DiagonalAxis) : ambientMap a.axes.rotation ez = a.target := by
  rw [a.axes.ambient_rotation]
  cases a <;> simp [DiagonalAxis.axes,DiagonalAxis.target,Background.LatitudeSlice.Axes.linear]

private theorem rotateK (F : Background.LatitudeSlice.Axes) (P : Background.Total) (w : Background.Vec) :
    Background.rotation (ambientTotal F.rotation P) (ambientMap F.rotation w) = ambientTotal F.rotation (Background.rotation P w) := by
  apply Prod.ext <;> exact ((F.ambient_rotation _).trans (F.preserves_cross _ _)
    |>.trans (congrArg₂ (fun u v : Background.Vec => u ⨯₃ v) (F.ambient_rotation _).symm (F.ambient_rotation _).symm)).symm

private theorem rotateV (F : Background.LatitudeSlice.Axes) (P : Background.Total) (w : Background.Vec) :
    V (ambientTotal F.rotation P) (ambientMap F.rotation w) = ambientTotal F.rotation (V P w) := by
  apply Prod.ext (ambientMap F.rotation).map_zero.symm
  have he := congrArg Prod.snd (rotateK F P w)
  exact he

private theorem J_as_rotation (P : Background.Total) (w : Background.Vec) :
    J P w = Background.rotation P w - (2:ℝ) • V P w := by
  apply Prod.ext
  · simp [J,V,Background.rotation]
  · change -(w ⨯₃ P.2) = (w ⨯₃ P.2) - (2:ℝ) • (w ⨯₃ P.2)
    module

/-- Evaluation of the unrotated coordinate formulas for either normalized
tensor is exactly the first prescribed tensor on the rotated tangent columns. -/
theorem diagonalLinear_rotated (a : DiagonalAxis) (c s : ℝ) (d : Vec) (t : ℝ) (i j : Fin 4) :
    diagonalLinear a c s d t i j =
      let R := ambientTotal a.axes.rotation
      Perturbation.first (R (rayPoint c s d t)) (t:=1) (by norm_num) a.amplitudes
        (R (rayColumn c s d t i)) (R (rayColumn c s d t j)) := by
  let P := rayPoint c s d t
  let X := rayColumn c s d t
  let R := ambientTotal a.axes.rotation
  let L := ambientMap a.axes.rotation
  let K := fun w r => Background.metric P (t:=1) (by norm_num) (X r) (Background.rotation P w)
  let U := fun w r => Background.metric P (t:=1) (by norm_num) (X r) (V P w)
  have hk (w r) : flat (R P) (t:=1) (by norm_num) (Background.rotation (R P) (L w)) (R (X r)) = K w r := by
    simp only [flat,LinearMap.coe_mk,AddHom.coe_mk,K]
    rw [rotateK,metric_orthogonal,Background.metric_symmetric]
  have hu (w r) : flat (R P) (t:=1) (by norm_num) (V (R P) (L w)) (R (X r)) = U w r := by
    simp only [flat,LinearMap.coe_mk,AddHom.coe_mk,U]
    rw [rotateV,metric_orthogonal,Background.metric_symmetric]
  have hj (w r) : flat (R P) (t:=1) (by norm_num) (J (R P) (L w)) (R (X r)) = K w r-2*U w r := by
    rw [J_as_rotation]
    simp only [flat,LinearMap.coe_mk,AddHom.coe_mk,Background.metric_symmetric (R P) (t:=1) (by norm_num) _ (R (X r))]
    change Perturbation.flat (R P) (t:=1) (by norm_num) (R (X r)) (_-_) = _
    rw [map_sub,map_smul]
    simp only [smul_eq_mul]
    simp only [flat,LinearMap.coe_mk,AddHom.coe_mk] at hk hu ⊢
    rw [Background.metric_symmetric _ _ (R (X r)),Background.metric_symmetric _ _ (R (X r)),hk,hu]
  have hvp : V P (P.1+P.2) = V P P.1 := by simp [V,map_add,cross_self]
  have hU (r) : U (P.1+P.2) r = U P.1 r := by simp only [U,hvp]
  have hK (r) : K (P.1+P.2) r + K (P.2-P.1) r = 2*K P.2 r := by
    let f := Perturbation.flat P (t:=1) (by norm_num) (X r)
    change f _ + f _ = 2*f _
    rw [←map_add,←show (2:ℝ) • f (Background.rotation P P.2) = 2*f (Background.rotation P P.2) from rfl,←map_smul]
    congr 1
    rw [map_add,map_sub]
    module
  have hdot : (R P).1 ⬝ᵥ (R P).2 = dot3 P.1 P.2 := by
    rw [show (R P).1 = L P.1 from rfl,show (R P).2 = L P.2 from rfl,ambientMap_dot]
    simp [dot3,Matrix.vec3_dotProduct,add_assoc]
  have hab : (R P).1+(R P).2 = L (P.1+P.2) := (map_add L _ _).symm
  have hba : (R P).2-(R P).1 = L (P.2-P.1) := (map_sub L _ _).symm
  have ht : L ez = a.target := diagonal_axis_image a
  change firstContraction a.channel (dot3 P.1 P.2) id P.1 P.2 K U i j =
    Perturbation.first (R P) (t:=1) (by norm_num) a.amplitudes (R (X i)) (R (X j))
  cases a <;> dsimp only [DiagonalAxis.target] at ht <;>
    simp [DiagonalAxis.channel,firstContraction,Perturbation.first,DiagonalAxis.amplitudes,
      tensorA,tensorB,sym_apply,←ht,hab,hba,hdot,-map_add,-map_sub,hk,hu,hj,hK,hU] <;> ring

end Petersen.Certificate.BackgroundJets
