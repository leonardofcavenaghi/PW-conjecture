import Petersen.ReflectionCD

/-! # Sign symmetry of the entire assembled pure c,d metric -/

noncomputable section
namespace Petersen.MetricFamily
open Background Perturbation Reflection Matrix
open scoped Matrix

namespace EquatorConjugation

def R : Block₃ := Matrix.diagonal ![1,1,-1]
def conjugate (M : Block₃) := R * M * R

private theorem RR : R*R=1 := by
  rw [R,diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonal]
private theorem Rt : Rᵀ = R := Matrix.diagonal_transpose _
private theorem Ri : R⁻¹ = R := Matrix.inv_eq_left_inv RR

theorem R_apply (x : Vec) : R *ᵥ x = reflect ez x := by
  ext i
  fin_cases i <;> simp [R,mulVec_diagonal,reflect_apply,ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  ring

theorem conjugate_pair (M : Block₃) (x y : Vec) :
    Schur.pair (conjugate M) x y = Schur.pair M (reflect ez x) (reflect ez y) := by
  simp only [Schur.pair,conjugate,←R_apply,← mulVec_mulVec]
  rw [dotProduct_mulVec,← mulVec_transpose,Rt]

private theorem conjugate_mul (A B : Block₃) : conjugate (A*B)=conjugate A * conjugate B := by
  unfold conjugate
  have hh (C : Block₃) : R*(R*C)=C := by rw [←Matrix.mul_assoc,RR,one_mul]
  simp only [Matrix.mul_assoc,hh]
private theorem conjugate_inv (A : Block₃) : conjugate A⁻¹=(conjugate A)⁻¹ := by
  simp only [conjugate,Matrix.mul_inv_rev,Ri,Matrix.mul_assoc]
private theorem conjugate_transpose (A : Block₃) : conjugate Aᵀ=(conjugate A)ᵀ := by
  simp only [conjugate,transpose_mul,Rt,Matrix.mul_assoc]
theorem conjugate_upper (A B C : Block₃) :
    conjugate (Schur.upperBlock A B C) = Schur.upperBlock (conjugate A) (conjugate B) (conjugate C) := by
  have hadd (D E : Block₃) : conjugate (D+E)=conjugate D+conjugate E := by simp only [conjugate,mul_add,add_mul]
  simp only [Schur.upperBlock,hadd,conjugate_mul,conjugate_inv,conjugate_transpose]

theorem conjugate_of_pair {M N : Block₃}
    (h : ∀ x y, Schur.pair M (reflect ez x) (reflect ez y) = Schur.pair N x y) :
    conjugate M=N := by
  ext i j
  rw [←pair_single (conjugate M) i j,conjugate_pair,h,pair_single]

end EquatorConjugation
open EquatorConjugation

private theorem tangent_north (n x : Vec) :
    tangentProjection (reflect ez n) (reflect ez x) = reflect ez (tangentProjection n x) := by
  have hu : ez ⬝ᵥ ez=1 := by norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  simp only [tangentProjection_apply,dot_reflect hu,map_sub,map_smul]

/-- Equatorial reflection commutes with the full Schur assembly whenever it
intertwines the prescribed tensors and preserves the base amplitude. -/
theorem fullForm_equator_of_prescribed {t : ℝ} (ht : 0<t) (a b : Amplitudes) (q : ℝ) {p p' : Petersen.Total}
    (hp : Cheeger.ambientPoint p' = both ez (Cheeger.ambientPoint p)) (hc : a.c=b.c)
    {f : Petersen.Total → CorrectionValues}
    (he : ∀ X Y, prescribedTensor ht a f q p' (both ez X) (both ez Y)=prescribedTensor ht b f q p X Y)
    (X Y : Background.Total) :
    fullForm ht a f q p' (both ez X) (both ez Y)=fullForm ht b f q p X Y := by
  have hp₁ : Cheeger.point p'.1 = reflect ez (Cheeger.point p.1) := congrArg Prod.fst hp
  have hp₂ : Cheeger.point p'.2 = reflect ez (Cheeger.point p.2) := congrArg Prod.snd hp
  have hu : ez ⬝ᵥ ez=1 := by norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  have HB : conjugate (baseMatrix t a.c q p'.1)=baseMatrix t b.c q p.1 := by
    apply conjugate_of_pair
    intro x y
    simp only [baseMatrix,←Matrix.toBilin'_apply',Schur.pair,Matrix.toBilin'_toMatrix',baseTensor_apply]
    change base (Cheeger.point p'.1) t a.c q (reflect ez x) (reflect ez y)=base (Cheeger.point p.1) t b.c q x y
    rw [hp₁,base_north_reflect,hc]
  have HM : conjugate (mixedMatrix ht a f q p')=mixedMatrix ht b f q p := by
    apply conjugate_of_pair
    intro x y
    rw [mixedMatrix_pair,mixedMatrix_pair,hp₂,tangent_north]
    simpa only [both,LinearMap.prodMap_apply,map_zero] using
      he (x,0) (0,tangentProjection (Cheeger.point p.2) y)
  have HV : conjugate (vertMatrix ht a f q p')=vertMatrix ht b f q p := by
    apply conjugate_of_pair
    intro x y
    rw [vertMatrix_pair,vertMatrix_pair,hp₂,tangent_north,tangent_north,dot_reflect hu,dot_reflect hu]
    congr 1
    simpa only [both,LinearMap.prodMap_apply,map_zero] using he
      (0,tangentProjection (Cheeger.point p.2) x) (0,tangentProjection (Cheeger.point p.2) y)
  change blockCLM (Schur.upperBlock (baseMatrix t a.c q p'.1) _ _) (mixedMatrix ht a f q p') (vertMatrix ht a f q p')
    (both ez X) (both ez Y) = blockCLM (Schur.upperBlock (baseMatrix t b.c q p.1) _ _) _ _ X Y
  simp only [blockCLM_apply,Schur.blockForm]
  change Schur.pair _ (reflect ez X.1) (reflect ez Y.1) + Schur.pair _ (reflect ez X.1) (reflect ez Y.2) +
    Schur.pair _ (reflect ez Y.1) (reflect ez X.2) + Schur.pair _ (reflect ez X.2) (reflect ez Y.2) = _
  simp only [←conjugate_pair,conjugate_upper,HB,HM,HV]

/-- Reflection across the equator reverses precisely the d amplitude in the
actual metric, including the nonlinear horizontal Schur term. -/
theorem pureCD_fullForm_reflect {t : ℝ} (ht : 0<t) (c d q : ℝ) {p p' : Petersen.Total}
    (hp : Cheeger.ambientPoint p' = both ez (Cheeger.ambientPoint p))
    {f : Petersen.Total → CorrectionValues} (hχ : ∀ x, (f x).chi=0) (X Y : Background.Total) :
    fullForm ht (pureCD c d) f q p' (both ez X) (both ez Y) =
      fullForm ht (pureCD c (-d)) f q p X Y :=
  fullForm_equator_of_prescribed ht (pureCD c d) (pureCD c (-d)) q (p:=p) (p':=p') hp rfl (f:=f)
    (pureCD_prescribed_reflect ht c d q hp hχ) X Y

end Petersen.MetricFamily
