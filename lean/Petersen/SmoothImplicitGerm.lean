import Petersen.NormalMinimum
import Mathlib.Analysis.Normed.Ring.Units

/-! # Smoothness on a neighborhood for a smooth implicit equation -/

noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace Petersen

variable {P V E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Nearby derivatives of an invertible bounded linear map are invertible,
also when the source and target Banach spaces differ. -/
theorem isOpen_invertible_clm : IsOpen {L : V →L[ℝ] E | L.IsInvertible} := by
  apply isOpen_iff_mem_nhds.mpr
  intro L hL
  obtain ⟨e,rfl⟩ := hL
  let G := fun J : V →L[ℝ] E => e.symm.toContinuousLinearMap.comp J
  have hG : Continuous G := continuous_const.clm_comp continuous_id
  have h₁ : G e = 1 := by ext x; exact e.symm_apply_apply x
  have he : ∀ᶠ J in 𝓝 e.toContinuousLinearMap, IsUnit (G J) :=
    (hG.tendsto _).eventually (Units.isOpen.mem_nhds (h₁ ▸ isUnit_one))
  filter_upwards [he] with J hJ
  obtain ⟨u,hu⟩ := hJ
  refine ⟨(ContinuousLinearEquiv.ofUnit u).trans e,?_⟩
  ext x
  have hx := congrArg (fun A : V →L[ℝ] V => e (A x)) hu
  exact hx.trans (e.apply_symm_apply (J x))

/-- The branch of a globally smooth implicit equation is smooth at each
point of an open neighborhood. This is stronger than infinite-order
differentiability at the center alone. -/
theorem eventually_smooth_implicit {F : P × V → E} (hF : ContDiff ℝ ∞ F) (p : P × V)
    (hI : (fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ P V).IsInvertible) :
    let h := hF.contDiffAt (x:=p)
    let φ := h.implicitFunction (by simp) hI
    ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ φ x := by
  let h := hF.contDiffAt (x:=p)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let φ := h.implicitFunction hn hI
  change ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ φ x
  have h₀ : φ p.1=p.2 := h.implicitFunction_apply_self hn hI
  have hφ : ContinuousAt φ p.1 := (h.contDiffAt_implicitFunction hn hI).continuousAt
  have ht : Tendsto (fun x => (x,φ x)) (𝓝 p.1) (𝓝 p) := by simpa only [id_eq,h₀,Prod.mk.eta] using (continuousAt_id.prodMk hφ).tendsto
  let J := fun q : P × V => fderiv ℝ F q ∘L ContinuousLinearMap.inr ℝ P V
  have hJ : Continuous J := (hF.fderiv_right (m:=∞) (by simp)).continuous.clm_comp continuous_const
  have hunit : ∀ᶠ q in 𝓝 p, (J q).IsInvertible := (hJ.tendsto p).eventually (isOpen_invertible_clm.mem_nhds hI)
  have hgraph := h.eventually_apply_eq_iff_implicitFunction hn hI
  filter_upwards [ht hunit,ht hgraph.eventually_nhds,h.eventually_apply_implicitFunction hn hI] with x hx hnear hxF
  let q := (x,φ x)
  let hq := hF.contDiffAt (x:=q)
  let η := hq.implicitFunction hn hx
  have hη : ContDiffAt ℝ ∞ η x := hq.contDiffAt_implicitFunction hn hx
  have hη₀ : η x = φ x := hq.implicitFunction_apply_self hn hx
  have he : Tendsto (fun y => (y,η y)) (𝓝 x) (𝓝 q) := by simpa only [q,id_eq,hη₀] using (continuousAt_id.prodMk hη.continuousAt).tendsto
  apply hη.congr_of_eventuallyEq
  filter_upwards [he hnear,hq.eventually_apply_implicitFunction hn hx] with y hy hFy
  exact hy.mp (hFy.trans hxF)

end Petersen
