import Petersen.DiagonalAxisSchur

/-! # Orthogonal covariance of Schur assembly for independent axes -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Reflection Antipodal
open scoped Matrix

private def conjugate (S A : Block₃) := Sᵀ*A*S

private theorem conjugate_pair (S A : Block₃) (x y : Vec) :
    Schur.pair (conjugate S A) x y=Schur.pair A (S *ᵥ x) (S *ᵥ y) := by
  simp only [Schur.pair,conjugate,←mulVec_mulVec]
  rw [dotProduct_mulVec,←mulVec_transpose,transpose_transpose]

private theorem conjugate_of_pair (S M N : Block₃)
    (h : ∀ x y, Schur.pair M (S *ᵥ x) (S *ᵥ y)=Schur.pair N x y) : conjugate S M=N := by
  ext i j
  rw [←pair_single (conjugate S M) i j,conjugate_pair,h,pair_single]

private theorem conjugate_upper {S : Block₃} (hS : Sᵀ*S=1) (A M C : Block₃) :
    conjugate S (Schur.upperBlock A M C)=Schur.upperBlock (conjugate S A) (conjugate S M) (conjugate S C) := by
  have hSt : S*Sᵀ=1 := mul_eq_one_comm.mp hS
  have hinv : S⁻¹=Sᵀ := Matrix.inv_eq_left_inv hS
  have hinvt : (Sᵀ)⁻¹=S := Matrix.inv_eq_left_inv hSt
  have pair (D : Block₃) : S*(Sᵀ*D)=D := by rw [←Matrix.mul_assoc,hSt,one_mul]
  simp only [conjugate,Schur.upperBlock,mul_add,add_mul,Matrix.mul_inv_rev,hinv,hinvt,transpose_mul,transpose_transpose,
    Matrix.mul_assoc,pair]

theorem base_pair (t : ℝ) (x y : Vec) : Schur.pair (abBase t) x y=(2*(1+t))⁻¹*(x ⬝ᵥ y) := by
  rw [abBase,Schur.pair,← Matrix.toBilin'_apply',Matrix.toBilin'_toMatrix']; rfl

/-- Orthogonal maps commute with the radial extension, the vertical inverse,
and the completed horizontal block for any transported prescribed tensor. -/
theorem assemble_orthogonal (L : Vec →ₗ[ℝ] Vec) (hL : ∀ u v, L u ⬝ᵥ L v=u ⬝ᵥ v)
    (n : Vec) (t : ℝ) (F G : Tensor) (h : ∀ X Y,F (L.prodMap L X) (L.prodMap L Y)=G X Y)
    (X Y : Background.Total) :
    assemble (L n) t F (L.prodMap L X) (L.prodMap L Y)=assemble n t G X Y := by
  let S := L.toMatrix'
  have hS (x : Vec) : S *ᵥ x=L x := L.toMatrix'_mulVec x
  have h1 : conjugate S 1=1 := conjugate_of_pair S 1 1 (fun u v=>by simpa only [Schur.pair,one_mulVec,hS] using hL u v)
  have ho : Sᵀ*S=1 := by simpa only [conjugate,mul_one] using h1
  have pL (v : Vec) : tangentProjection (L n) (L v)=L (tangentProjection n v) := by
    simp only [tangentProjection_apply,hL,map_sub,map_smul]
  have hb : conjugate S (abBase t)=abBase t := conjugate_of_pair _ _ _ (fun x y=>by simp only [base_pair,hS,hL])
  have hm : conjugate S (mixed (L n) F)=mixed n G := by
    apply conjugate_of_pair
    intro x y
    simp only [hS,mixed_pair,pL]
    simpa only [LinearMap.prodMap_apply,map_zero] using h (x,0) (0,tangentProjection n y)
  have hv : conjugate S (vertical (L n) F)=vertical n G := by
    apply conjugate_of_pair
    intro x y
    simp only [hS,vertical_pair,pL,hL]
    congr 1
    simpa only [LinearMap.prodMap_apply,map_zero] using h (0,tangentProjection n x) (0,tangentProjection n y)
  simp only [assemble,blockCLM_apply,Schur.blockForm,LinearMap.prodMap_apply]
  change Schur.pair _ (L X.1) (L Y.1)+Schur.pair _ (L X.1) (L Y.2)+
    Schur.pair _ (L Y.1) (L X.2)+Schur.pair _ (L X.2) (L Y.2)=_
  simp only [←hS X.1,←hS X.2,←hS Y.1,←hS Y.2,←conjugate_pair,conjugate_upper ho,hb,hm,hv]

def flipAxes (b : Vec) (W : Axes) : Axes := (reflect b W.1,reflect b W.2)

/-- Reflection across the torus sends each diagonal-channel axis to its
ordinary reflected vector. This is an equality of the full assembled
metric, for every parameter and every pair of ambient arguments. -/
theorem form_reflect {b : Vec} (hb : b ⬝ᵥ b=1) (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) :
    form (both b p) ht W q (both b X) (both b Y)=form p ht (flipAxes b W) q X Y := by
  apply assemble_orthogonal (reflect b) (dot_reflect hb)
  intro x y
  change prescribed (both b p) ht W q (both b x) (both b y)=prescribed p ht (flipAxes b W) q x y
  simp only [prescribed_apply,flipAxes,
    metric_reflect hb p x y ht,(tensors_reflect hb p x y ht W.1).1,(tensors_reflect hb p x y ht W.2).2]

end Petersen.DiagonalAxes
