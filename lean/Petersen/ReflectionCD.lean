import Petersen.ReflectionTensors
import Petersen.SmoothFamily

/-! # Equatorial reflection sends the pure d amplitude to its negative -/

noncomputable section
namespace Petersen.MetricFamily
open Perturbation Background Reflection Matrix
open scoped Matrix

abbrev pureCD (c d : ℝ) : Amplitudes := ⟨0,0,c,d⟩

private theorem north_unit : ez ⬝ᵥ ez=1 := by norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
private theorem reflect_ex : reflect ez ex = ex := by ext i; fin_cases i <;> norm_num [reflect_apply,ex,ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
private theorem reflect_ez : reflect ez ez = -ez := by ext i; fin_cases i <;> norm_num [reflect_apply,ex,ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]

private theorem rotation_north (p : Background.Total) :
    rotation (both ez p) ez = both ez (rotation p ez) := by
  have h := rotation_reflect north_unit p ez
  rw [reflect_ez,map_neg,neg_inj] at h
  exact h

private theorem rotation_east (p : Background.Total) :
    rotation (both ez p) ex = -(both ez (rotation p ex)) := by
  simpa only [reflect_ex] using rotation_reflect north_unit p ex

theorem vertical_north_reflect (p : Background.Total) : V (both ez p) ez = both ez (V p ez) := by
  apply Prod.ext
  · exact (reflect ez).map_zero.symm
  · have he := congrArg Prod.snd (rotation_north p)
    exact he

theorem pureCD_coefficients {t : ℝ} (ht : 0<t) (c d : ℝ) (p X Y : Background.Total)
    (f f' : CorrectionValues) :
    first (both ez p) ht (pureCD c d) (both ez X) (both ez Y) = first p ht (pureCD c (-d)) X Y ∧
    second (both ez p) ht (pureCD c d) f' (both ez X) (both ez Y) = second p ht (pureCD c (-d)) f X Y := by
  let R := both ez
  have Kz (x) : flat (R p) ht (rotation (R p) ez) (R x) = flat p ht (rotation p ez) x := by
    rw [rotation_north]; exact metric_reflect north_unit _ _ _ _
  have Kx (x) : flat (R p) ht (rotation (R p) ex) (R x) = -flat p ht (rotation p ex) x := by
    simpa only [reflect_ex] using (axisFlat_reflect north_unit p x ht ex).1
  have Vz (x) : flat (R p) ht (V (R p) ez) (R x) = flat p ht (V p ez) x := by
    rw [vertical_north_reflect]; exact metric_reflect north_unit _ _ _ _
  have zz : metric (R p) ht (rotation (R p) ez) (rotation (R p) ez) = metric p ht (rotation p ez) (rotation p ez) := by
    rw [rotation_north]; exact metric_reflect north_unit _ _ _ _
  have zx : metric (R p) ht (rotation (R p) ez) (rotation (R p) ex) = -metric p ht (rotation p ez) (rotation p ex) := by
    change flat (R p) ht (rotation (R p) ez) (rotation (R p) ex) = _
    rw [rotation_east,map_neg,Kz]; rfl
  have xx : metric (R p) ht (rotation (R p) ex) (rotation (R p) ex) = metric p ht (rotation p ex) (rotation p ex) := by
    change flat (R p) ht (rotation (R p) ex) (rotation (R p) ex) = _
    conv_lhs => arg 2; rw [rotation_east]
    rw [map_neg,Kx,neg_neg]; rfl
  change first (R p) _ _ (R X) (R Y) = _ ∧ second (R p) _ _ _ (R X) (R Y) = _
  simp only [first,second,zero_smul,zero_add,add_zero,zero_pow (by decide : 2≠0),zero_mul,mul_zero,
    LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,sym_apply,Kx,Kz,Vz,zz,zx,xx]
  constructor <;> ring

theorem pureCD_prescribed_reflect {t : ℝ} (ht : 0<t) (c d q : ℝ) {p p' : Petersen.Total}
    (hp : Cheeger.ambientPoint p' = both ez (Cheeger.ambientPoint p))
    {f : Petersen.Total → CorrectionValues} (hχ : ∀ x, (f x).chi=0) (X Y : Background.Total) :
    prescribedTensor ht (pureCD c d) f q p' (both ez X) (both ez Y) =
      prescribedTensor ht (pureCD c (-d)) f q p X Y := by
  simp only [prescribedTensor_apply,hp,third,hχ,zero_smul,LinearMap.zero_apply,mul_zero,add_zero,
    metric_reflect north_unit,(pureCD_coefficients ht c d _ X Y (f p) (f p')).1,
    (pureCD_coefficients ht c d _ X Y (f p) (f p')).2]

theorem base_north_reflect (t c q : ℝ) (p x y : Vec) :
    base (reflect ez p) t c q (reflect ez x) (reflect ez y) = base p t c q x y := by
  have hw : ez ⨯₃ reflect ez p = reflect ez (ez ⨯₃ p) := congrArg Prod.fst (rotation_north (p,p))
  simp only [base,baseRound,hw,dot_reflect north_unit]

end Petersen.MetricFamily
