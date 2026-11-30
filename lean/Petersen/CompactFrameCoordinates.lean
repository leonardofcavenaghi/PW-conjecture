import Petersen.CompactPlaneReduction
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-! # Coordinates for a varying round-orthonormal covector frame

The derivative of the fixed chart into the ambient Euclidean space admits
a continuous family of left inverses near its center. Applying this inverse
to the raised covectors gives continuous coordinates for both tangent vectors.
-/

noncomputable section
open Manifold Filter Topology
open scoped ContDiff
namespace Petersen.CompactPlanes
open SphereChart

theorem base_continuous : Continuous base := by
  have h₁ : Continuous (fun f : Frame => Cheeger.coords.symm f.val.1.1) := by fun_prop
  have h₂ : Continuous (fun f : Frame => Cheeger.coords.symm f.val.1.2) := by fun_prop
  exact (h₁.subtype_mk _).prodMk (h₂.subtype_mk _)

private theorem raised_continuous {w : Frame → Background.Total} (hw : Continuous w) (t : ℝ) :
    Continuous (fun f : Frame => Background.cometricHalf f.val.1 t (w f)) := by
  change Continuous (fun f : Frame =>
    w f + t • (Cheeger.rotationL f.val.1) ((Cheeger.momentumL f.val.1) (w f)))
  fun_prop

private theorem raised_eq {t : ℝ} (ht : 0<t) (f : Frame) {v : E₄} {w : Background.Total}
    (h : BackgroundTime.flatVector ht (base f) v = w) :
    Background.cometricHalf f.val.1 t w = Cheeger.ambientD (base f) v := by
  rw [← base_ambient f,← Background.cometricEquiv_apply _ ht,← h,BackgroundTime.flatVector,
    LinearEquiv.apply_symm_apply]

private theorem near_invertible {Z : Type*} [TopologicalSpace Z] {z : Z}
    {M : Z → E₄ →L[ℝ] E₄} (h : ContinuousAt M z) (h₀ : M z = ContinuousLinearMap.id ℝ E₄) :
    ∀ᶠ w in 𝓝 z, (M w).IsInvertible := by
  have hunit : IsUnit (M z) := h₀ ▸ isUnit_one
  filter_upwards [h.tendsto.eventually (Units.isOpen.mem_nhds hunit)] with w hw
  obtain ⟨u,hu⟩ := hw
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := (↑(u⁻¹) : E₄ →L[ℝ] E₄))
  · change M w * ↑(u⁻¹) = 1
    rw [←hu,Units.mul_inv]
  · change ↑(u⁻¹) * M w = 1
    rw [←hu,Units.inv_mul]

/-- Near any compact frame, the base point and both raised tangent vectors
have continuous coordinates in the fixed inverse chart centered at its base. -/
theorem local_coordinates {t : ℝ} (ht : 0<t) (f₀ : Frame) :
    let e := extChartAt totalModel (base f₀)
    ∃ x a b : Frame → E₄, x f₀=0 ∧ ContinuousAt x f₀ ∧ ContinuousAt a f₀ ∧ ContinuousAt b f₀ ∧
      ∀ᶠ f in 𝓝 f₀, e.symm (x f)=base f ∧ (mfderiv 𝓘(ℝ,E₄) totalModel e.symm (x f)).IsInvertible ∧
        mfderiv 𝓘(ℝ,E₄) totalModel e.symm (x f) (a f)=first ht f ∧
        mfderiv 𝓘(ℝ,E₄) totalModel e.symm (x f) (b f)=second ht f := by
  let p := base f₀
  let e := extChartAt totalModel p
  let x (f : Frame) : E₄ := e (base f)
  let J (z : E₄) : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel e.symm z
  let A := fderiv ℝ (Cheeger.ambientPoint ∘ e.symm)
  have hx : ContinuousAt x f₀ := (continuousAt_extChartAt (I:=totalModel) p).comp (f:=base) (x:=f₀) base_continuous.continuousAt
  have hx₀ : x f₀ = 0 := center_eq_zero p
  have hs : ContDiff ℝ ∞ (Cheeger.ambientPoint ∘ e.symm) :=
    contMDiff_iff_contDiff.mp (Cheeger.ambientPoint_smooth.comp (inverseChart_smooth p))
  have hA : Continuous A := (hs.fderiv_right (m:=∞) (by simp)).continuous
  have hAJ (z v : E₄) : A z v = Cheeger.ambientD (e.symm z) (J z v) := by
    have he := mfderiv_comp z (Cheeger.ambientPoint_smooth.mdifferentiable (by simp) _)
      ((inverseChart_smooth p).mdifferentiable (by simp) z)
    rw [mfderiv_eq_fderiv,Cheeger.ambientD_eq] at he
    exact congrArg (fun F : E₄ →L[ℝ] Background.Total => F v) he
  have hJ {z : E₄} (hz : z ∈ e.target) : (J z).IsInvertible := by
    have he := isInvertible_mfderivWithin_extChartAt_symm (I:=totalModel) hz
    have hr : Set.range totalModel = Set.univ := by rw [ModelWithCorners.range_prod]; simp
    rwa [hr,mfderivWithin_univ] at he
  have hinj : Function.Injective (A 0) := by
    obtain ⟨d,hd⟩ := hJ (z:=0) (hx₀ ▸ e.map_source (mem_extChartAt_source p))
    intro u v huv
    apply d.injective
    change d.toContinuousLinearMap u = d.toContinuousLinearMap v
    rw [hd]
    exact Cheeger.ambientD_injective _ ((hAJ _ _).symm.trans (huv.trans (hAJ _ _)))
  let hL := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  let L := hL.leftInverse
  let M (f : Frame) := L.comp (A (x f))
  have hM : ContinuousAt M f₀ := continuousAt_const.clm_comp (hA.continuousAt.comp hx)
  have hM₀ : M f₀ = ContinuousLinearMap.id ℝ E₄ := by
    apply ContinuousLinearMap.ext
    intro v
    change L (A (x f₀) v) = v
    rw [hx₀]
    exact hL.leftInverse_leftInverse v
  let V (w : Frame → Background.Total) (f : Frame) := (M f).inverse (L (Background.cometricHalf f.val.1 t (w f)))
  have hV {w : Frame → Background.Total} (hw : Continuous w) : ContinuousAt (V w) f₀ := by
    have hi := contDiffAt_map_inverse (n:=∞) (ContinuousLinearEquiv.refl ℝ E₄)
    rw [show (ContinuousLinearEquiv.refl ℝ E₄).toContinuousLinearMap = M f₀ from hM₀.symm] at hi
    exact (hi.continuousAt.comp hM).clm_apply (L.continuous.comp (raised_continuous hw t)).continuousAt
  refine ⟨x,V (fun f => f.val.2.1),V (fun f => f.val.2.2),hx₀,hx,hV (by fun_prop),hV (by fun_prop),?_⟩
  have hsource : ∀ᶠ f in 𝓝 f₀, base f ∈ e.source :=
    base_continuous.continuousAt (extChartAt_source_mem_nhds p)
  filter_upwards [hsource,near_invertible hM hM₀] with f hsrc hMinv
  have hb : e.symm (x f) = base f := e.left_inv hsrc
  have hj := hJ (e.map_source hsrc)
  refine ⟨hb,hj,?_,?_⟩
  all_goals
    have lift {w : Frame → Background.Total} {v : E₄} (hw : BackgroundTime.flatVector ht (base f) v = w f) :
        J (x f) (V w f) = v := by
      obtain ⟨d,hd⟩ := hj
      obtain ⟨u,hu⟩ := d.surjective v
      change d.toContinuousLinearMap u = v at hu
      rw [hd] at hu
      have ha : A (x f) u = Background.cometricHalf f.val.1 t (w f) := by
        rw [hAJ,hu,hb,raised_eq ht f hw]
      have hv : V w f = u := hMinv.inverse_apply_eq.mpr (congrArg L ha.symm)
      exact hv ▸ hu
  · exact lift (w:=fun q => q.val.2.1) (v:=first ht f) (first_flat ht f)
  · exact lift (w:=fun q => q.val.2.2) (v:=second ht f) (second_flat ht f)

end Petersen.CompactPlanes
