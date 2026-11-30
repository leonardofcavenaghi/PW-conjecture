import Petersen.Schur
import Mathlib.Tactic.Ring

/-! # Affine interpolation of two Schur-completed metrics

With a common vertical block, interpolation of the completed metrics adds a
positive semidefinite term to the interpolated base block. For an interior
weight this term vanishes exactly when the mixed blocks agree.
-/

noncomputable section
namespace Petersen.Schur
open Matrix
open scoped Matrix

def blockLerp {I J : Type*} (s : ℝ) (A B : Matrix I J ℝ) : Matrix I J ℝ :=
  (1-s) • A+s • B

variable {H V : Type*} [Fintype V] [DecidableEq V]

/-- The difference between first completing and first interpolating the blocks.
The algebraic identity holds at every real weight. -/
theorem upperBlock_lerp (s : ℝ) (g₀ g₁ : Matrix H H ℝ) (B₀ B₁ : Matrix H V ℝ)
    (C : Matrix V V ℝ) :
    blockLerp s (upperBlock g₀ B₀ C) (upperBlock g₁ B₁ C) =
      upperBlock (blockLerp s g₀ g₁) (blockLerp s B₀ B₁) C+
        (s*(1-s)) • ((B₀-B₁)*C⁻¹*(B₀-B₁)ᵀ) := by
  simp only [blockLerp,upperBlock,transpose_add,transpose_sub,transpose_smul,
    Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  ring

/-- The obstruction paired on one base vector is the vertical squared length
of the change in its horizontal lift, before multiplying by the weight. -/
theorem pair_lerp_defect [Fintype H] (D : Matrix H V ℝ) {C : Matrix V V ℝ}
    (hs : C.IsSymm) (hc : StrictlyPositive C) (x : H → ℝ) :
    pair (D*C⁻¹*Dᵀ) x x=pair C (correction D C x) (correction D C x) := by
  simpa [blockForm,upperBlock,pair] using
    complete_square (0 : Matrix H H ℝ) D C hs hc.isUnit_det (x,0) (x,0)

/-- Affine interpolation through an interior parameter gives the prescribed
interpolated base metric if and only if the two endpoint mixed blocks agree. -/
theorem upperBlock_lerp_eq_iff [Fintype H] {s : ℝ} (hs₀ : 0<s) (hs₁ : s<1)
    (g₀ g₁ : Matrix H H ℝ) (B₀ B₁ : Matrix H V ℝ) {C : Matrix V V ℝ}
    (hs : C.IsSymm) (hc : StrictlyPositive C) :
    blockLerp s (upperBlock g₀ B₀ C) (upperBlock g₁ B₁ C) =
      upperBlock (blockLerp s g₀ g₁) (blockLerp s B₀ B₁) C ↔ B₀=B₁ := by
  have hw : s*(1-s) ≠ 0 := mul_ne_zero hs₀.ne' (sub_ne_zero.mpr hs₁.ne')
  rw [upperBlock_lerp]
  constructor
  · intro h
    have hGram : (B₀-B₁)*C⁻¹*(B₀-B₁)ᵀ=0 :=
      (smul_eq_zero.mp (add_eq_left.mp h)).resolve_left hw
    have hrow (x : H → ℝ) : (B₀-B₁)ᵀ *ᵥ x=0 := by
      have hlen:=pair_lerp_defect (B₀-B₁) hs hc x
      rw [hGram] at hlen
      have hzero : correction (B₀-B₁) C x=0 := by
        by_contra hn
        exact (hc _ hn).ne' (by simpa [pair] using hlen.symm)
      have h' := congrArg (C *ᵥ ·) hzero
      change C *ᵥ (C⁻¹ *ᵥ ((B₀-B₁)ᵀ *ᵥ x))=C *ᵥ 0 at h'
      rwa [mulVec_mulVec _ C C⁻¹,C.mul_nonsing_inv hc.isUnit_det,one_mulVec,mulVec_zero] at h'
    have hm : (B₀-B₁)ᵀ=0 := Matrix.mulVec_injective (funext fun x=>by simpa using hrow x)
    exact sub_eq_zero.mp (by simpa using congrArg Matrix.transpose hm)
  · rintro rfl
    simp

/-- A common horizontal lift allows even different vertical blocks: in these
coordinates the mixed blocks are K*Cᵢ and the lift of x is (x,-Kᵀx). -/
theorem upperBlock_lerp_common_lift (s : ℝ) (g₀ g₁ : Matrix H H ℝ) (K : Matrix H V ℝ)
    {C₀ C₁ : Matrix V V ℝ} (h₀ : C₀.IsSymm) (h₁ : C₁.IsSymm)
    (hi₀ : IsUnit C₀.det) (hi₁ : IsUnit C₁.det) (hi : IsUnit (blockLerp s C₀ C₁).det) :
    blockLerp s (upperBlock g₀ (K*C₀) C₀) (upperBlock g₁ (K*C₁) C₁) =
      upperBlock (blockLerp s g₀ g₁) (blockLerp s (K*C₀) (K*C₁)) (blockLerp s C₀ C₁) := by
  have h (g : Matrix H H ℝ) (C : Matrix V V ℝ) (hs : C.IsSymm) (hu : IsUnit C.det) :
      upperBlock g (K*C) C = g+K*C*Kᵀ := by
    rw [upperBlock,transpose_mul,hs.eq,Matrix.mul_assoc K C C⁻¹,C.mul_nonsing_inv hu,Matrix.mul_one,←Matrix.mul_assoc]
  have hs : (blockLerp s C₀ C₁).IsSymm := by
    change (blockLerp s C₀ C₁)ᵀ=_
    simp [blockLerp,h₀.eq,h₁.eq]
  have hB : blockLerp s (K*C₀) (K*C₁)=K*blockLerp s C₀ C₁ := by
    simp only [blockLerp,Matrix.mul_add,Matrix.mul_smul]
  rw [hB,h _ _ h₀ hi₀,h _ _ h₁ hi₁,h _ _ hs hi]
  simp only [blockLerp,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_add]
  abel

end Petersen.Schur
