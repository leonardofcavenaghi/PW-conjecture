import Petersen.ReflectionCDCurvature
import Petersen.MixedNormalForcing

/-! # Equatorial reflection of the full four-amplitude submersion metric -/

noncomputable section
namespace Petersen.MetricFamily
open Background Reflection Perturbation Matrix
open scoped Matrix

def reverseD (a : Amplitudes) : Amplitudes := ⟨a.A,a.B,a.c,-a.d⟩

abbrev ReflectionInvariant (f : Petersen.Total → CorrectionValues) :=
  ∀ p p', Cheeger.ambientPoint p'=both ez (Cheeger.ambientPoint p) → f p'=f p

theorem relative_reflection_invariant (A B C : ℝ → ℝ) : ReflectionInvariant (MixedHalfTurn.relativeFields A B C) := by
  intro p p' hp
  have hu : ez ⬝ᵥ ez=1 := by norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  have h : RelativeExtension.relativeCos p'=RelativeExtension.relativeCos p := by
    change inner ℝ _ _=inner ℝ _ _
    simp only [Cheeger.inner_coords]
    change (Cheeger.ambientPoint p').1 ⬝ᵥ (Cheeger.ambientPoint p').2=_
    rw [hp]; exact dot_reflect hu _ _
  simp [MixedHalfTurn.relativeFields,RelativeExtension.extend,h]

theorem full_coefficients_equator (P X Y : Background.Total) {t : ℝ} (ht : 0<t)
    (a : Amplitudes) (f : CorrectionValues) :
    first (both ez P) ht a (both ez X) (both ez Y)=first P ht (reverseD a) X Y ∧
    second (both ez P) ht a f (both ez X) (both ez Y)=second P ht (reverseD a) f X Y ∧
    third (both ez P) ht f (both ez X) (both ez Y)=third P ht f X Y := by
  have hu : ez ⬝ᵥ ez=1 := by norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  have hx : reflect ez ex=ex := by ext i; fin_cases i <;> norm_num [reflect_apply,ez,ex,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  have hy : reflect ez ey=ey := by ext i; fin_cases i <;> norm_num [reflect_apply,ez,ey,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  have hA : tensorA (both ez P) ht (both ez X) (both ez Y)=tensorA P ht X Y := by
    simpa only [hx] using (tensors_reflect hu P X Y ht ex).1
  have hB : tensorB (both ez P) ht (both ez X) (both ez Y)=tensorB P ht X Y := by
    simpa only [hy] using (tensors_reflect hu P X Y ht ey).2
  have hV (W : Vec) (hW : reflect ez W=W) (Z : Background.Total) :
      flat (both ez P) ht (V (both ez P) W) (both ez Z)= -flat P ht (V P W) Z := by
    simpa only [hW] using (axisFlat_reflect hu P Z ht W).2.2
  have hVz (Z : Background.Total) : flat (both ez P) ht (V (both ez P) ez) (both ez Z)=flat P ht (V P ez) Z := by
    rw [vertical_north_reflect]
    exact metric_reflect hu _ _ _ ht
  obtain ⟨h₁,h₂⟩ := pureCD_coefficients ht a.c a.d P X Y f f
  simp only [first,second,pureCD,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,zero_pow
    (by decide : 2≠0),zero_mul,mul_zero,zero_add,add_zero] at h₁ h₂
  constructor
  · simp only [first,reverseD,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,hA,hB]
    linarith only [h₁]
  constructor
  · simp only [second,reverseD,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,sym_apply,
      hV ex hx,hV ey hy,hVz] at h₂ ⊢
    linear_combination h₂
  · simp only [third,LinearMap.smul_apply,smul_eq_mul,sym_apply,hVz]

theorem fullForm_equator_reflect {t : ℝ} (ht : 0<t) (a : Amplitudes) {f : Petersen.Total → CorrectionValues}
    (hf : ReflectionInvariant f) (s : ℝ) {p p' : Petersen.Total} (hp : Cheeger.ambientPoint p'=both ez (Cheeger.ambientPoint p))
    (X Y : Background.Total) : fullForm ht a f s p' (both ez X) (both ez Y)=fullForm ht (reverseD a) f s p X Y := by
  apply fullForm_equator_of_prescribed ht a (reverseD a) s hp rfl _ X Y
  intro U V
  have hu : ez ⬝ᵥ ez=1 := by norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  obtain ⟨h₁,h₂,h₃⟩ := full_coefficients_equator (Cheeger.ambientPoint p) U V ht a (f p)
  rw [prescribedTensor_apply,prescribedTensor_apply,hp,hf _ _ hp,metric_reflect hu,h₁,h₂,h₃]

end Petersen.MetricFamily
