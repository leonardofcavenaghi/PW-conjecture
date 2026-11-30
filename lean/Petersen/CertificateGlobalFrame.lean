import Petersen.SchurTaylor

/-! # Schur assembly in arbitrary sphere tangent frames -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Matrix MetricFamily Perturbation
open scoped Matrix Manifold

def frameRows (u : Fin 2 → E₂) : Block := Matrix.of fun i j => components (u i) j

private theorem rows_entry (A U V : Block) (i j : Fin 2) :
    (U*A*Vᵀ) i j = Schur.pair A (U i) (V j) := by
  simp [Schur.pair,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem upper_change_frame (A B C U V : Block) (hv : IsUnit V.det) :
    Schur.upperBlock (U*A*Uᵀ) (U*B*Vᵀ) (V*C*Vᵀ) = U*Schur.upperBlock A B C*Uᵀ := by
  have ht : IsUnit Vᵀ.det := by rwa [Matrix.det_transpose]
  simp only [Schur.upperBlock,Matrix.mul_add,Matrix.add_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.mul_inv_rev,Matrix.mul_assoc,
    Vᵀ.mul_nonsing_inv_cancel_left _ ht,V.nonsing_inv_mul_cancel_left _ hv]

def frameBaseBlock {t : ℝ} (a : Amplitudes) (q : ℝ) (p : Petersen.Total) (u : Fin 2 → E₂) : Block :=
  Matrix.of fun i j => base (Cheeger.point p.1) t a.c q
    (Cheeger.sphereDifferential p.1 (u i)) (Cheeger.sphereDifferential p.1 (u j))

def frameMixedBlock {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (q : ℝ) (p : Petersen.Total) (u v : Fin 2 → E₂) : Block :=
  Matrix.of fun i j => prescribed ht a f q p (u i,0) (0,v j)

def frameVerticalBlock {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (q : ℝ) (p : Petersen.Total) (v : Fin 2 → E₂) : Block :=
  Matrix.of fun i j => prescribed ht a f q p (0,v i) (0,v j)

variable {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (q : ℝ) (p : Petersen.Total) (u v : Fin 2 → E₂)

theorem frameBase_eq : frameBaseBlock (t:=t) a q p u =
    frameRows u*baseBlock t a q p.1*(frameRows u)ᵀ := by
  let M := (baseTensor t a.c q (Cheeger.point p.1)).toContinuousBilinearMap
  let F := pullbackPair (E:=E₂) M (Cheeger.sphereDifferential p.1)
  have he (X Y : E₂) : F X Y = base (Cheeger.point p.1) t a.c q
      (Cheeger.sphereDifferential p.1 X) (Cheeger.sphereDifferential p.1 Y) :=
    baseTensor_apply _ _ _ _ _ _
  have hf : baseBlock t a q p.1 = frameMatrix F := Matrix.ext fun i j => (he _ _).symm
  ext i j
  rw [hf,rows_entry]
  exact (he _ _).symm.trans (frameMatrix_pair F _ _).symm

private def prescribedForm := pullbackPair (E:=E₄) (prescribedTensor ht a f q p).toContinuousBilinearMap
  (Cheeger.ambientD p)

private theorem prescribedForm_eq (X Y : E₄) :
    prescribedForm ht a f q p X Y = prescribed ht a f q p X Y := prescribedTensor_apply _ _ _ _ _ _ _

theorem frameMixed_eq : frameMixedBlock ht a f q p u v =
    frameRows u*mixedBlock ht a f q p*(frameRows v)ᵀ := by
  let F := (prescribedForm ht a f q p).bilinearComp (ContinuousLinearMap.inl ℝ E₂ E₂)
    (ContinuousLinearMap.inr ℝ E₂ E₂)
  have he (X Y : E₂) : F X Y = prescribed ht a f q p (X,0) (0,Y) := prescribedForm_eq _ _ _ _ _ _ _
  have hf : mixedBlock ht a f q p = frameMatrix F := Matrix.ext fun i j => (he _ _).symm
  ext i j
  rw [hf,rows_entry]
  exact (he _ _).symm.trans (frameMatrix_pair F _ _).symm

theorem frameVertical_eq : frameVerticalBlock ht a f q p v =
    frameRows v*verticalBlock ht a f q p*(frameRows v)ᵀ := by
  let F := (prescribedForm ht a f q p).bilinearComp (ContinuousLinearMap.inr ℝ E₂ E₂)
    (ContinuousLinearMap.inr ℝ E₂ E₂)
  have he (X Y : E₂) : F X Y = prescribed ht a f q p (0,X) (0,Y) := prescribedForm_eq _ _ _ _ _ _ _
  have hf : verticalBlock ht a f q p = frameMatrix F := Matrix.ext fun i j => (he _ _).symm
  ext i j
  rw [hf,rows_entry]
  exact (he _ _).symm.trans (frameMatrix_pair F _ _).symm

private theorem pair_zero_right (A : Block) (x : Components) : Schur.pair A x 0=0 := by simp [Schur.pair]
private theorem pair_zero_left (A : Block) (x : Components) : Schur.pair A 0 x=0 := by simp [Schur.pair]
private theorem components_zero : components (0:E₂)=0 := rfl

/-- Schur assembly on any base columns and any vertical basis is the actual
global `MetricFamily.assembled` evaluated on those tangent vectors. -/
theorem global_upper_in_frame (hv : IsUnit (frameRows v).det) (i j : Fin 2) :
    Schur.upperBlock (frameBaseBlock (t:=t) a q p u) (frameMixedBlock ht a f q p u v)
      (frameVerticalBlock ht a f q p v) i j = assembled ht a f q p (u i,0) (u j,0) := by
  rw [frameBase_eq,frameMixed_eq,frameVertical_eq,upper_change_frame _ _ _ _ _ hv,rows_entry]
  simp only [assembled,Schur.blockForm,splitComponents,components_zero,
    pair_zero_right,add_zero]
  rfl

theorem global_mixed_in_frame (i j : Fin 2) :
    frameMixedBlock ht a f q p u v i j = assembled ht a f q p (u i,0) (0,v j) := by
  rw [frameMixed_eq,rows_entry]
  simp only [assembled,Schur.blockForm,splitComponents,components_zero,pair_zero_left,
    pair_zero_right,add_zero,zero_add]
  rfl

theorem global_mixed_rev_in_frame (i j : Fin 2) :
    frameMixedBlock ht a f q p u v i j = assembled ht a f q p (0,v j) (u i,0) := by
  rw [frameMixed_eq,rows_entry]
  simp only [assembled,Schur.blockForm,splitComponents,components_zero,pair_zero_left,
    pair_zero_right,add_zero,zero_add]
  rfl

theorem global_vertical_in_frame (i j : Fin 2) :
    frameVerticalBlock ht a f q p v i j = assembled ht a f q p (0,v i) (0,v j) := by
  rw [frameVertical_eq,rows_entry]
  simp only [assembled,Schur.blockForm,splitComponents,components_zero,pair_zero_left,
    pair_zero_right,add_zero,zero_add]
  rfl

end Petersen.Certificate.BackgroundJets
