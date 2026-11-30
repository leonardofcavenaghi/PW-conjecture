import Petersen.FlatLocus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Extending the generic fixed-point calculations to exceptional flags

The second point can move along its common equator while the first point
and the axis stay fixed. Consequently the generic configurations are dense
even in each individual torus, including the equatorial cubic test torus.
-/

noncomputable section
open Matrix Set Filter Topology Real
open scoped Matrix
namespace Petersen.FlatLocus

def generic (q : Flag) : Prop :=
  Cheeger.point (base q).1 ≠ Cheeger.point (base q).2 ∧
  Cheeger.point (base q).1 ≠ -Cheeger.point (base q).2

private def rotateSecond (q : Flag) (t : ℝ) : Background.Vec :=
  cos t • Cheeger.point (base q).2 + sin t • (axis q ⨯₃ Cheeger.point (base q).2)

private theorem rotateSecond_unit (q : Flag) (t : ℝ) :
    rotateSecond q t ⬝ᵥ rotateSecond q t = 1 := by
  have h := equatorial q
  let p := Cheeger.point (base q).2
  let b := axis q
  have hp : p ⬝ᵥ p = 1 := h.second_unit
  have hb : b ⬝ᵥ b = 1 := h.axis_unit
  have hp' : p ⬝ᵥ b = 0 := h.second_perp
  change (cos t • p + sin t • (b ⨯₃ p)) ⬝ᵥ (cos t • p + sin t • (b ⨯₃ p)) = 1
  simp [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,cross_dot_cross,hp,hb,hp',
    dotProduct_comm b p,dotProduct_comm (b ⨯₃ p) p]
  nlinarith only [sin_sq_add_cos_sq t]

private def rotateFlag (q : Flag) (t : ℝ) : Flag := by
  let p := Cheeger.coords.symm (rotateSecond q t)
  have hu : inner ℝ p p = 1 := by
    rw [Cheeger.inner_coords]
    simpa only [p,Cheeger.coords.apply_symm_apply] using rotateSecond_unit q t
  have hmem : p ∈ Metric.sphere (0 : Cheeger.E₃) 1 := by
    rw [mem_sphere_zero_iff_norm]
    rw [real_inner_self_eq_norm_sq] at hu
    nlinarith only [hu,norm_nonneg p]
  refine ⟨(((base q).1,⟨p,hmem⟩),q.val.2),q.property.1,?_⟩
  change inner ℝ p q.val.2.val = 0
  rw [Cheeger.inner_coords]
  change Cheeger.coords (Cheeger.coords.symm _) ⬝ᵥ axis q = 0
  rw [Cheeger.coords.apply_symm_apply]
  have h : Cheeger.point (base q).2 ⬝ᵥ axis q = 0 := (equatorial q).second_perp
  simp [rotateSecond,add_dotProduct,smul_dotProduct,h,dotProduct_comm (axis q ⨯₃ _) (axis q)]

private theorem rotateFlag_continuous (q : Flag) : Continuous (rotateFlag q) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk _ continuous_const
  apply Continuous.prodMk continuous_const
  apply Continuous.subtype_mk
  apply Cheeger.coords.symm.continuous.comp
  exact (continuous_cos.smul continuous_const).add (continuous_sin.smul continuous_const)

private theorem rotateFlag_zero (q : Flag) : rotateFlag q 0 = q := by
  apply Subtype.ext
  refine Prod.ext ?_ (rfl : (rotateFlag q 0).val.2 = q.val.2)
  refine Prod.ext (rfl : (base (rotateFlag q 0)).1 = (base q).1) ?_
  apply Subtype.ext
  change Cheeger.coords.symm (rotateSecond q 0) = (base q).2.val
  simp [rotateSecond,Cheeger.point]

private theorem generic_rotateFlag {q : Flag} (hq : ¬generic q) {t : ℝ} (ht : sin t ≠ 0) :
    generic (rotateFlag q t) := by
  let p := Cheeger.point (base q).2
  let v := axis q ⨯₃ p
  have hP : p ⬝ᵥ p = 1 := (equatorial q).second_unit
  have hB : axis q ⬝ᵥ axis q = 1 := (equatorial q).axis_unit
  have hper : p ⬝ᵥ axis q = 0 := (equatorial q).second_perp
  have hV : v ⬝ᵥ v = 1 := by simp [v,cross_dot_cross,hB,hP,hper]
  have hpv : p ⬝ᵥ v = 0 := dot_cross_self _ _
  have h₂ : Cheeger.point (base (rotateFlag q t)).2 = rotateSecond q t := Cheeger.coords.apply_symm_apply _
  have hp₁ : Cheeger.point (base q).1 ⬝ᵥ v = 0 := by
    unfold generic at hq
    by_cases he : Cheeger.point (base q).1 = p
    · rw [he,hpv]
    · have hneg : Cheeger.point (base q).1 = -p := by by_contra hn; exact hq ⟨he,hn⟩
      rw [hneg,neg_dotProduct,hpv,neg_zero]
  have hd : rotateSecond q t ⬝ᵥ v = sin t := by
    change (cos t • p + sin t • v) ⬝ᵥ v = _
    simp [add_dotProduct,smul_dotProduct,hpv,hV]
  change Cheeger.point (base q).1 ≠ _ ∧ Cheeger.point (base q).1 ≠ -_
  rw [h₂]
  constructor <;> intro he <;> rw [he] at hp₁
  · exact ht (hd.symm.trans hp₁)
  · rw [neg_dotProduct,hd,neg_eq_zero] at hp₁; exact ht hp₁

/-- Density in each fixed-axis torus. This version preserves the angular
axis even when the original flag lies over the diagonal or antidiagonal. -/
theorem generic_dense_in_torus (q : Flag) :
    q ∈ closure {r : Flag | axis r = axis q ∧ generic r} := by
  by_cases hq : generic q
  · exact subset_closure ⟨rfl,hq⟩
  have hlim : Tendsto (rotateFlag q) (𝓝[>] (0:ℝ)) (𝓝 q) := by
    simpa only [rotateFlag_zero] using (((rotateFlag_continuous q).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  apply mem_closure_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)), nhdsWithin_le_nhds (gt_mem_nhds pi_pos)] with t ht hπ
  exact ⟨rfl,generic_rotateFlag hq (sin_pos_of_pos_of_lt_pi ht hπ).ne'⟩

/-- Any closed condition on the quotient extends from generic flags of a
specified torus to all flags of that torus. -/
theorem extend_from_generic_torus {S : Set Z} (hS : IsClosed S) (q : Flag)
    (hg : ∀ r : Flag, axis r = axis q → generic r → (⟦r⟧ : Z) ∈ S) : (⟦q⟧ : Z) ∈ S :=
  (closure_minimal (fun r hr => hg r hr.1 hr.2) (hS.preimage continuous_quotient_mk')) (generic_dense_in_torus q)

end Petersen.FlatLocus
