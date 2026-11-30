import Petersen.MixedGaugeGram
import Petersen.FlatLocus

/-! # Uniform quadratic-order estimates for the transverse constant axes -/

noncomputable section
open Matrix Filter Topology
open scoped Matrix
namespace Petersen.GaugeComparison
open Background Perturbation FlatLocus
local notation "V₃" => Background.Vec

private theorem ez_dot (b : V₃) : ez ⬝ᵥ b = b 2 := by
  simp only [dotProduct,Fin.sum_univ_three]
  change 0 * _ + 0 * _ + 1 * _ = _
  ring

theorem transverse_north_sq {b : V₃} (hb : b ⬝ᵥ b = 1) :
    transverseAxis b ez ⬝ᵥ transverseAxis b ez = (b 0)^2+(b 1)^2 := by
  have he : ez ⬝ᵥ ez = 1 := by rw [ez_dot]; rfl
  have h := hb
  simp only [dotProduct,Fin.sum_univ_three] at h
  simp only [transverseAxis,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm b ez,ez_dot,hb,he]
  change (1:ℝ) - _ - _ = _
  nlinarith

theorem transverse_north_norm (q : Flag) :
    ‖transverseAxis (axis q) ez‖ ≤ Real.sqrt (rho ⟦q⟧) := by
  let v := transverseAxis (axis q) ez
  have h : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = rho ⟦q⟧ := by
    rw [rho_components]; exact (by simpa only [dotProduct,Fin.sum_univ_three] using transverse_north_sq (equatorial q).axis_unit)
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  change |v i| ≤ _
  apply (Real.le_sqrt (abs_nonneg _) (rho_nonneg _)).2
  rw [sq_abs]
  fin_cases i
  all_goals first | change v 0 ^ 2 ≤ _ | change v 1 ^ 2 ≤ _ | change v 2 ^ 2 ≤ _
  all_goals nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

theorem transverse_components (q : Flag) (i : Fin 2) :
    |axis q (Fin.castSucc i)| ≤ Real.sqrt (rho ⟦q⟧) := by
  apply (Real.le_sqrt (abs_nonneg _) (rho_nonneg _)).2
  rw [sq_abs,rho_components]
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (axis q 0),sq_nonneg (axis q 1)]

/-- The factors bx or by and the in-plane part of ez give an O(ρ) error
uniformly even at the diagonal flags. The remaining smooth tensor factors
can be any continuously varying linear evaluations on the compact flag space. -/
theorem mixed_transverse_bound {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : Flag → V₃ →L[ℝ] W) (hA : Continuous A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (q : Flag) (i : Fin 2),
      ‖axis q i.castSucc • A q (transverseAxis (axis q) ez)‖ ≤ K*rho ⟦q⟧ := by
  obtain ⟨M,hM⟩ := isCompact_range hA |>.isBounded.exists_norm_le
  let K := max M 0
  have hk : 0 ≤ K := le_max_right _ _
  refine ⟨K,hk,fun q i => ?_⟩
  rw [norm_smul,Real.norm_eq_abs]
  have h₁ : ‖A q (transverseAxis (axis q) ez)‖ ≤ K*Real.sqrt (rho ⟦q⟧) := by
    apply ((A q).le_opNorm _).trans
    exact mul_le_mul ((hM _ (Set.mem_range_self q)).trans (le_max_left _ _)) (transverse_north_norm q)
      (norm_nonneg _) hk
  apply (mul_le_mul (transverse_components q i) h₁ (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
  rw [←mul_assoc,mul_comm _ K,mul_assoc,←sq,Real.sq_sqrt (rho_nonneg _)]

end Petersen.GaugeComparison
