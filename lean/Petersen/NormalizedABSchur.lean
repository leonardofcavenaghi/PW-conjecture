import Petersen.AntipodalTensors
import Petersen.SmoothFamily

/-! # Exact Schur assembly and antipodal covariance of the two normalized channels -/

noncomputable section
namespace Petersen.Antipodal
open Background Perturbation MetricFamily Matrix
open scoped Matrix Manifold ContDiff

def abTensor (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) : Tensor :=
  (Cheeger.ambientForm t p).toLinearMap₁₂+q • (A • tensorAWith p ht w+B • tensorBWith p ht w)

theorem abTensor_apply (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) :
    abTensor p ht w A B q X Y=prescribedAB p ht w A B q X Y := by
  simp [abTensor,prescribedAB,Cheeger.ambientForm_apply ht,smul_eq_mul]
  ring

def abMixed (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) : Block₃ :=
  ((abTensor p ht w A B q).comp (LinearMap.inl ℝ Vec Vec) ((LinearMap.inr ℝ Vec Vec).comp (tangentProjection p.2))).toMatrix'

def abVertical (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) : Block₃ :=
  let n := p.2
  let v := (LinearMap.inr ℝ Vec Vec).comp (tangentProjection n)
  ((abTensor p ht w A B q).comp v v+(dotProductBilin ℝ ℝ n).smulRight (dotProductBilin ℝ ℝ n)).toMatrix'

def abBase (t : ℝ) : Block₃ := LinearMap.BilinForm.toMatrix' ((2*(1+t))⁻¹ • (dotProductBilin ℝ ℝ : LinearMap.BilinForm ℝ Vec))

/-- The ambient form whose restriction to product tangents is the Schur
metric for Aa+Bb′ with both fixed directions normalized to w. The rank-one
radial term extends the vertical inverse off the actual normal bundle. -/
def abForm (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) :=
  let M := abMixed p ht w A B q
  let C := abVertical p ht w A B q
  blockCLM (Schur.upperBlock (abBase t) M C) M C

theorem mixed_apply (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) (u v : Vec) :
    Schur.pair (abMixed p ht w A B q) u v=prescribedAB p ht w A B q (u,0) (0,tangentProjection p.2 v) := by
  rw [abMixed,Schur.pair,← Matrix.toBilin'_apply',Matrix.toBilin'_toMatrix']
  exact abTensor_apply _ _ _ _ _ _ _ _

theorem vertical_apply (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) (u v : Vec) :
    Schur.pair (abVertical p ht w A B q) u v=prescribedAB p ht w A B q (0,tangentProjection p.2 u) (0,tangentProjection p.2 v)+
      (p.2 ⬝ᵥ u)*(p.2 ⬝ᵥ v) := by
  rw [abVertical,Schur.pair,← Matrix.toBilin'_apply',Matrix.toBilin'_toMatrix']
  exact congrArg (·+_) (abTensor_apply _ _ _ _ _ _ _ _)

theorem abMixed_flip (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) :
    abMixed (flipFirst p) ht w A B q= -abMixed p ht w (-A) B q := by
  ext i j
  let u : Vec := Pi.single i 1
  let v : Vec := Pi.single j 1
  rw [Matrix.neg_apply,← pair_single (abMixed (flipFirst p) ht w A B q) i j,← pair_single (abMixed p ht w (-A) B q) i j,mixed_apply,mixed_apply]
  have h := prescribedAB_flip p (-u,0) (0,tangentProjection p.2 v) ht w A B q
  have h₁ : flipFirst (-u,0)=(u,0) := Prod.ext (neg_neg u) rfl
  have h₂ : flipFirst (0,tangentProjection p.2 v)=(0,tangentProjection p.2 v) := Prod.ext neg_zero rfl
  rw [h₁,h₂] at h
  change prescribedAB (flipFirst p) ht w A B q (u,0) (0,tangentProjection p.2 v)=_
  rw [h,← abTensor_apply,← abTensor_apply]
  have hn : ((-u,0) : Background.Total)= -(u,0) := Prod.ext rfl neg_zero.symm
  rw [hn]
  simp only [map_neg,LinearMap.neg_apply]
  rfl

theorem abVertical_flip (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) :
    abVertical (flipFirst p) ht w A B q=abVertical p ht w (-A) B q := by
  ext i j
  rw [← pair_single (abVertical (flipFirst p) ht w A B q) i j,← pair_single (abVertical p ht w (-A) B q) i j,vertical_apply,vertical_apply]
  have h (v : Vec) : flipFirst (0,v)=(0,v) := Prod.ext neg_zero rfl
  simpa only [h,snd_flip] using congrArg (·+_) (prescribedAB_flip p (0,tangentProjection p.2 (Pi.single i 1))
    (0,tangentProjection p.2 (Pi.single j 1)) ht w A B q)

theorem abForm_flip (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) :
    abForm (flipFirst p) ht w A B q (flipFirst X) (flipFirst Y)=abForm p ht w (-A) B q X Y := by
  simp only [abForm,abMixed_flip,abVertical_flip,Schur.upperBlock,Matrix.neg_mul,Matrix.transpose_neg,Matrix.mul_neg,neg_neg,
    blockCLM_apply,Schur.blockForm,Schur.pair,fst_flip,snd_flip,Matrix.mulVec_neg,Matrix.neg_mulVec,
    neg_dotProduct,dotProduct_neg,neg_neg]

theorem abVertical_zero {t : ℝ} (ht : 0<t) (p : Petersen.Total) (w : Vec) (A B : ℝ) :
    IsUnit (abVertical (Cheeger.ambientPoint p) ht w A B 0).det := by
  let a : Amplitudes := ⟨0,0,0,0⟩
  let f (_ : Petersen.Total) : CorrectionValues := ⟨0,0,0,0,0,0⟩
  have he : abVertical (Cheeger.ambientPoint p) ht w A B 0=vertMatrix ht a f 0 p := by
    ext i j
    rw [← pair_single (abVertical (Cheeger.ambientPoint p) ht w A B 0) i j,← pair_single (vertMatrix ht a f 0 p) i j,vertical_apply,vertMatrix_pair,prescribedTensor_apply]
    simp only [prescribedAB,zero_mul,zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (3:ℕ)≠0),add_zero]
    rfl
  rw [he]
  exact (vert_zero_positive ht a (f:=f) p).isUnit_det

end Petersen.Antipodal
