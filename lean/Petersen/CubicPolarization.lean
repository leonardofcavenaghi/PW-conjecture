import Petersen.AmplitudeJets
import Petersen.CubicSelection

/-! # Restricting a homogeneous cubic to the pure c,d amplitude plane -/

noncomputable section
namespace Petersen.CubicSelection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Curried trilinear polarization of the third derivative. -/
def trilinear (T : E [×3]→L[ℝ] ℝ) : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (MultilinearMap.ofSubsingleton ℝ E _ (0 : Fin 1)).symm T.toMultilinearMap.curryRight.curryRight

theorem trilinear_diag (T : E [×3]→L[ℝ] ℝ) (v : E) : trilinear T v v v = T (fun _ => v) := by
  change T (Fin.snoc (Fin.snoc (fun _ : Fin 1 => v) v) v) = _
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Evenness in d and vanishing along the pure c ray determine the
whole homogeneous cubic from its value on the diagonal c=d=1. -/
theorem pure_cubic_of_even (T : E [×3]→L[ℝ] ℝ) (u v : E)
    (h₀ : T (fun _ => u) = 0)
    (heven : ∀ c d : ℝ, T (fun _ => c • u + (-d) • v) = T (fun _ => c • u + d • v))
    (c d : ℝ) : T (fun _ => c • u+d • v) = c*d^2*T (fun _ => u+v) := by
  let L := trilinear T
  have ed (a b : ℝ) : L (a • u + -b • v) (a • u + -b • v) (a • u + -b • v) =
      L (a • u+b • v) (a • u+b • v) (a • u+b • v) := by
    simpa only [L,trilinear_diag] using heven a b
  have e₀ : L u u u = 0 := (trilinear_diag T u).trans h₀
  have average (a b : ℝ) : L (a • u+b • v) (a • u+b • v) (a • u+b • v) =
      a*b^2*mixedCoefficient L u v := by
    have eqn := ed a b
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,e₀] at eqn ⊢
    unfold mixedCoefficient
    linear_combination -(1/2:ℝ)*eqn
  have e₁ : L (u+v) (u+v) (u+v) = mixedCoefficient L u v := by simpa using average 1 1
  rw [←trilinear_diag,←trilinear_diag]
  exact (average c d).trans (congrArg (c*d^2*·) e₁.symm)

/-- In degree two, the same reflection removes the mixed term. The values
on u and on u+v therefore determine the restriction to their span. -/
theorem pure_quadratic_of_even (T : E [×2]→L[ℝ] ℝ) (u v : E)
    (h₀ : T (fun _ => u) = 0)
    (heven : ∀ c d : ℝ, T (fun _ => c • u + (-d) • v) = T (fun _ => c • u + d • v))
    (c d : ℝ) : T (fun _ => c • u+d • v) = d^2*T (fun _ => u+v) := by
  let L := (MultilinearMap.ofSubsingleton ℝ E _ (0:Fin 1)).symm T.toMultilinearMap.curryRight
  have diag (w : E) : L w w = T (fun _ => w) := by
    change T (Fin.snoc (fun _ : Fin 1 => w) w) = _
    congr 1
    ext i
    fin_cases i <;> rfl
  have e₀ : L u u=0 := (diag _).trans h₀
  have e₁ : L (u + -v) (u + -v) = L (u+v) (u+v) := by
    simpa only [diag,one_smul,neg_smul] using heven 1 1
  simp only [map_add,map_neg,LinearMap.add_apply,LinearMap.neg_apply,e₀] at e₁
  rw [←diag,←diag]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,e₀]
  linear_combination ((d^2-c*d)/2)*e₁

end Petersen.CubicSelection
