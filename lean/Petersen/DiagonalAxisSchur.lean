import Petersen.NormalizedABSchur

/-! # The two diagonal channels with independent rotation axes -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal
open scoped Matrix

abbrev Axes := Vec × Vec

theorem axes_zero (p X Y : Background.Total) {t : ℝ} (ht : 0<t) :
    tensorAWith p ht 0 X Y=0 ∧ tensorBWith p ht 0 X Y=0 := by
  have hf : flat p ht 0=0 := by
    apply LinearMap.ext; intro v
    change metric p ht 0 v=0
    rw [metric_symmetric]
    exact (flat p ht v).map_zero
  have hf' : flat p ht (0,0)=0 := hf
  simp [tensorAWith,tensorBWith,J,V,hf,hf',sym_apply]

theorem axes_smul (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (u : Vec) (a : ℝ) :
    tensorAWith p ht (a • u) X Y=a*tensorAWith p ht u X Y ∧
    tensorBWith p ht (a • u) X Y=a*tensorBWith p ht u X Y := by
  have h:= tensors_axis_sub_smul p X Y ht (a • u) u a
  rw [sub_self,(axes_zero p X Y ht).1,(axes_zero p X Y ht).2] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem axes_add (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (u v : Vec) :
    tensorAWith p ht (u+v) X Y=tensorAWith p ht u X Y+tensorAWith p ht v X Y ∧
    tensorBWith p ht (u+v) X Y=tensorBWith p ht u X Y+tensorBWith p ht v X Y := by
  have h := tensors_axis_sub_smul p X Y ht (u+v) v 1
  simp only [one_smul,add_sub_cancel_right,one_mul] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

def prescribed (p : Background.Total) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) : Tensor :=
  (Cheeger.ambientForm t p).toLinearMap₁₂+q • (tensorAWith p ht W.1+tensorBWith p ht W.2)

theorem prescribed_apply (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) :
    prescribed p ht W q X Y=metric p ht X Y+q*(tensorAWith p ht W.1 X Y+tensorBWith p ht W.2 X Y) := by
  simp [prescribed,Cheeger.ambientForm_apply ht,smul_eq_mul,mul_add]

theorem prescribed_symmetric (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) :
    prescribed p ht W q X Y=prescribed p ht W q Y X := by
  simp only [prescribed_apply,tensorAWith,tensorBWith,LinearMap.smul_apply,LinearMap.sub_apply]
  rw [metric_symmetric p ht X Y]
  simp only [sym_swap _ _ X Y]

def mixed (n : Vec) (F : Tensor) : Block₃ :=
  (F.comp (LinearMap.inl ℝ Vec Vec) ((LinearMap.inr ℝ Vec Vec).comp (tangentProjection n))).toMatrix'

def vertical (n : Vec) (F : Tensor) : Block₃ :=
  let v := (LinearMap.inr ℝ Vec Vec).comp (tangentProjection n)
  (F.comp v v+(dotProductBilin ℝ ℝ n).smulRight (dotProductBilin ℝ ℝ n)).toMatrix'

def assemble (n : Vec) (t : ℝ) (F : Tensor) :=
  let M := mixed n F
  let C := vertical n F
  blockCLM (Schur.upperBlock (abBase t) M C) M C

def form (p : Background.Total) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) :=
  assemble p.2 t (prescribed p ht W q)

theorem mixed_pair (n u v : Vec) (F : Tensor) :
    Schur.pair (mixed n F) u v=F (u,0) (0,tangentProjection n v) := by
  rw [mixed,Schur.pair,←Matrix.toBilin'_apply',Matrix.toBilin'_toMatrix']; rfl

theorem vertical_pair (n u v : Vec) (F : Tensor) :
    Schur.pair (vertical n F) u v=F (0,tangentProjection n u) (0,tangentProjection n v)+(n ⬝ᵥ u)*(n ⬝ᵥ v) := by
  rw [vertical,Schur.pair,←Matrix.toBilin'_apply',Matrix.toBilin'_toMatrix']; rfl

theorem vertical_symm (n : Vec) {F : Tensor} (hF : ∀ X Y,F X Y=F Y X) : (vertical n F).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [←pair_single (vertical n F) j i,←pair_single (vertical n F) i j,vertical_pair,vertical_pair,hF,mul_comm]

theorem common_axis (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) :
    form p ht (A • w,B • w) q=abForm p ht w A B q := by
  have he : prescribed p ht (A • w,B • w) q=abTensor p ht w A B q := by
    apply LinearMap.ext; intro X; apply LinearMap.ext; intro Y
    simp only [prescribed_apply,abTensor_apply,prescribedAB,(axes_smul p X Y ht w A).1,(axes_smul p X Y ht w B).2]
  rw [form,he]
  rfl

/-- The original, uncorrected A,B-only Schur metric is the member with
independent axes A e_x and B e_y. -/
theorem original_axes (p : Petersen.Total) {t : ℝ} (ht : 0<t) (A B q : ℝ) :
    form (Cheeger.ambientPoint p) ht (A • ex,B • ey) q =
      fullForm ht ⟨A,B,0,0⟩ (fun _=>⟨0,0,0,0,0,0⟩) q p := by
  have hF : prescribed (Cheeger.ambientPoint p) ht (A • ex,B • ey) q =
      prescribedTensor ht ⟨A,B,0,0⟩ (fun _=>⟨0,0,0,0,0,0⟩) q p := by
    apply LinearMap.ext; intro X; apply LinearMap.ext; intro Y
    rw [prescribed_apply,prescribedTensor_apply,(axes_smul _ X Y ht ex A).1,(axes_smul _ X Y ht ey B).2]
    simp [first,second,third,
      smul_eq_mul]
  have hbase : baseTensor t 0 q (Cheeger.point p.1)=
      (2*(1+t))⁻¹ • (dotProductBilin ℝ ℝ : LinearMap.BilinForm ℝ Vec) := by simp [baseTensor]
  simp only [form,assemble,hF,fullForm,baseMatrix,hbase]
  rfl

end Petersen.DiagonalAxes
