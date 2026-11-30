import Petersen.Reflection
import Petersen.Antipodal
import Petersen.DiagonalRotation

/-! # Equivariance and parity of the normalized Section 5 tensors -/

noncomputable section
namespace Petersen.Perturbation
open Background Matrix Reflection
open scoped Matrix

/-- The constant rotation axis is an argument so that reflection and the
two normalized quadratic tests use the same tensors. -/
def tensorAWith (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) : Tensor :=
  sym (flat p ht (V p (p.1+p.2))) (3 • flat p ht (rotation p w)+(69/20 : ℝ) • flat p ht (J p w))

def tensorBWith (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) : Tensor :=
  let K w := flat p ht (rotation p w)
  let V' w := flat p ht (V p w)
  5 • sym (K (p.1+p.2)+K (p.2-p.1)) (V' w) -
    (p.1 ⬝ᵥ p.2) • sym (V' (p.1+p.2)) ((7/4 : ℝ) • K w+(11/4 : ℝ) • flat p ht (J p w))

@[simp] theorem tensorAWith_ex (p : Background.Total) {t : ℝ} (ht : 0<t) : tensorAWith p ht ex=tensorA p ht := rfl
@[simp] theorem tensorBWith_ey (p : Background.Total) {t : ℝ} (ht : 0<t) : tensorBWith p ht ey=tensorB p ht := rfl

private theorem flat_first_neg (p v x : Background.Total) {t : ℝ} (ht : 0<t) :
    flat p ht (-v) x= -flat p ht v x := by
  change metric p ht (-v) x= -metric p ht v x
  simp only [metric_symmetric p ht _ x]
  exact (flat p ht x).map_neg v

private theorem flat_first_sub (p v w x : Background.Total) {t : ℝ} (ht : 0<t) :
    flat p ht (v-w) x=flat p ht v x-flat p ht w x := by
  change metric p ht (v-w) x=metric p ht v x-metric p ht w x
  simp only [metric_symmetric p ht _ x]
  exact (flat p ht x).map_sub v w

private theorem flat_first_smul (p v x : Background.Total) {t : ℝ} (ht : 0<t) (a : ℝ) :
    flat p ht (a • v) x=a*flat p ht v x := by
  change metric p ht (a • v) x=a*metric p ht v x
  simp only [metric_symmetric p ht _ x]
  exact (flat p ht x).map_smul a v

theorem reflect_involution {b : Vec} (hb : b ⬝ᵥ b=1) (w : Vec) : reflect b (reflect b w)=w := by
  simp only [reflect_apply,dotProduct_sub,dotProduct_smul,smul_eq_mul,hb,mul_one]
  ext i; simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring

private theorem J_reflect {b : Vec} (hb : b ⬝ᵥ b=1) (p : Background.Total) (w : Vec) :
    J (both b p) (reflect b w)= -(both b (J p w)) := by
  apply Prod.ext (cross_reflect hb w p.1)
  change -(reflect b w ⨯₃ reflect b p.2)= -reflect b (-(w ⨯₃ p.2))
  simp only [cross_reflect hb,map_neg]

private theorem V_reflect {b : Vec} (hb : b ⬝ᵥ b=1) (p : Background.Total) (w : Vec) :
    V (both b p) (reflect b w)= -(both b (V p w)) := by
  apply Prod.ext
  · change 0= -reflect b 0; simp
  · exact cross_reflect hb w p.2

theorem axisFlat_reflect {b : Vec} (hb : b ⬝ᵥ b=1) (p X : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) :
    flat (both b p) ht (rotation (both b p) (reflect b w)) (both b X)= -flat p ht (rotation p w) X ∧
    flat (both b p) ht (J (both b p) (reflect b w)) (both b X)= -flat p ht (J p w) X ∧
    flat (both b p) ht (V (both b p) (reflect b w)) (both b X)= -flat p ht (V p w) X := by
  simp only [rotation_reflect hb,J_reflect hb,V_reflect hb,flat_first_neg]
  exact ⟨congrArg Neg.neg (metric_reflect hb p _ X ht),congrArg Neg.neg (metric_reflect hb p _ X ht),
    congrArg Neg.neg (metric_reflect hb p _ X ht)⟩

theorem tensors_reflect {b : Vec} (hb : b ⬝ᵥ b=1) (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) :
    tensorAWith (both b p) ht w (both b X) (both b Y) = tensorAWith p ht (reflect b w) X Y ∧
    tensorBWith (both b p) ht w (both b X) (both b Y) = tensorBWith p ht (reflect b w) X Y := by
  have he (v) := axisFlat_reflect hb p v ht
  have ha (v) := axisFlat_reflect hb p v ht (reflect b w)
  simp only [reflect_involution hb] at ha
  have hs : (both b p).1+(both b p).2=reflect b (p.1+p.2) := ((reflect b).map_add p.1 p.2).symm
  have hd : (both b p).2-(both b p).1=reflect b (p.2-p.1) := ((reflect b).map_sub p.2 p.1).symm
  have hk : (both b p).1 ⬝ᵥ (both b p).2=p.1 ⬝ᵥ p.2 := dot_reflect hb _ _
  simp only [tensorAWith,tensorBWith,sym_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,
    hs,hd,hk,fun v=>(ha v).1,fun v=>(ha v).2.1,fun v=>(ha v).2.2,fun v w=>(he v w).1,fun v w=>(he v w).2.2]
  constructor <;> ring

theorem tensors_axis_sub_smul (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (w b : Vec) (r : ℝ) :
    tensorAWith p ht (w-r • b) X Y=tensorAWith p ht w X Y-r*tensorAWith p ht b X Y ∧
    tensorBWith p ht (w-r • b) X Y=tensorBWith p ht w X Y-r*tensorBWith p ht b X Y := by
  have hK : rotation p (w-r • b)=rotation p w-r • rotation p b := (rotation p).map_sub w _ |>.trans (by rw [map_smul])
  have hJ : J p (w-r • b)=J p w-r • J p b := by
    apply Prod.ext
    · have he := congrArg (fun X : Background.Total=>X.1) hK; exact he
    · change -((w-r • b) ⨯₃ p.2)= -(w ⨯₃ p.2)-r • -(b ⨯₃ p.2)
      rw [show (w-r • b) ⨯₃ p.2=w ⨯₃ p.2-r • (b ⨯₃ p.2) from (congrArg (fun X : Background.Total=>X.2) hK),smul_neg,neg_sub,sub_neg_eq_add]
      abel
  have hV : V p (w-r • b)=V p w-r • V p b := by apply Prod.ext <;> simp [V]
  simp only [tensorAWith,tensorBWith,sym_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    smul_eq_mul,hK,hJ,hV,flat_first_sub,flat_first_smul]
  constructor <;> ring

/-- The odd channels are precisely the axis projections onto the torus normal.
The even channels use the in-plane component of their respective axes. -/
theorem tensors_reflection_parts {b : Vec} (hb : b ⬝ᵥ b=1) (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) :
    let r := b ⬝ᵥ w
    let A := tensorAWith p ht w X Y
    let B := tensorBWith p ht w X Y
    let A' := tensorAWith (both b p) ht w (both b X) (both b Y)
    let B' := tensorBWith (both b p) ht w (both b X) (both b Y)
    (A-A')/2=r*tensorAWith p ht b X Y ∧ (B-B')/2=r*tensorBWith p ht b X Y ∧
    (A+A')/2=tensorAWith p ht (w-r • b) X Y ∧ (B+B')/2=tensorBWith p ht (w-r • b) X Y := by
  dsimp only
  rw [(tensors_reflect hb p X Y ht w).1,(tensors_reflect hb p X Y ht w).2,reflect_apply]
  simp only [(tensors_axis_sub_smul p X Y ht w b _).1,(tensors_axis_sub_smul p X Y ht w b _).2]
  and_intros <;> ring

/-- Along the entire torus every even part annihilates one angular argument,
including the horizontal argument entering the quadratic Schur correction. -/
theorem evenTensors_angular {p : Background.Total} {b : Vec} (h : Equatorial p b) {t : ℝ} (ht : 0<t)
    (w : Vec) (u v : ℝ) (Y : Background.Total) :
    tensorAWith p ht (w-(b ⬝ᵥ w) • b) (angular p b u v) Y=0 ∧
    tensorBWith p ht (w-(b ⬝ᵥ w) • b) (angular p b u v) Y=0 := by
  have hw : (w-(b ⬝ᵥ w) • b) ⬝ᵥ b=0 := by
    rw [sub_dotProduct,smul_dotProduct,h.axis_unit,dotProduct_comm b w]; simp
  simp [tensorAWith,tensorBWith,sym_apply,V_flat_angular h ht,rotation_flat_angular h ht,J_flat_angular h ht,
    -map_sub,-map_add,sub_dotProduct,add_dotProduct,h.first_perp,h.second_perp,hw]

end Petersen.Perturbation
