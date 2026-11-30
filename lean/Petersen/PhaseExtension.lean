import Petersen.DiagonalPhaseParity
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Gluing smooth phase jets through the exceptional alignment angles -/

noncomputable section
namespace Petersen.DiagonalAxes
open Real Filter Topology Metric Set Function Coefficients Antipodal
open scoped ContDiff

theorem generic_phase_frequent (δ : ℝ) : ∃ᶠ θ in 𝓝 δ,sin θ≠0 := by
  let D:=range (fun n : ℤ=>(n:ℝ)*π)
  have hd : Dense Dᶜ := (countable_range _).dense_compl ℝ
  have he := mem_closure_iff_frequently.mp (hd δ)
  exact he.mono fun θ hθ h=>hθ (sin_eq_zero_iff.mp h)

private theorem generic_pair_frequent (p : ℝ×ℝ) : ∃ᶠ z in 𝓝 p,sin z.2≠0 := by
  have h : Tendsto (fun x : ℝ=>(p.1,x)) (𝓝 p.2) (𝓝 p) := by simpa using (continuous_const.prodMk continuous_id).tendsto p.2
  exact h.frequently (generic_phase_frequent p.2)

/-- Local smooth representatives agreeing with the generic phase data
glue uniquely along the two missing phase lines. -/
theorem smooth_phase_extension {u : ℝ×ℝ → ℝ}
    (hlocal : ∀ p,∃ f : ℝ×ℝ → ℝ,ContDiffAt ℝ ∞ f p ∧ ∀ᶠ z in 𝓝 p,sin z.2≠0 → f z=u z) :
    ∃ F : ℝ×ℝ → ℝ,ContDiff ℝ ∞ F ∧ ∀ z,sin z.2≠0 → F z=u z := by
  choose f hsm he using hlocal
  let F (p : ℝ×ℝ) := f p p
  have hg (p : ℝ×ℝ) : F =ᶠ[𝓝 p] f p := by
    filter_upwards [((hsm p).of_le (show (1:ℕ∞ω)≤∞ by decide)).eventually (by simp),(he p).eventually_nhds] with z hsz hez
    apply tendsto_nhds_unique_of_frequently_eq (hsm z).continuousAt.tendsto hsz.continuousAt.tendsto
    exact ((generic_pair_frequent z).and_eventually ((he z).and hez)).mono fun _ h=> (h.2.1 h.1).trans (h.2.2 h.1).symm
  exact ⟨F,contDiff_iff_contDiffAt.mpr (fun p=>(hsm p).congr_of_eventuallyEq (hg p)),fun z=> (he z).self_of_nhds⟩

theorem extend_phase_symmetries {u F : ℝ → ℝ} (hcont : Continuous F) (he : ∀ x,sin x≠0 → F x=u x)
    (hE : ∀ x,u (-x)=u x) (hper : Periodic u (2*π)) :
    (∀ x,F (-x)=F x) ∧ Periodic F (2*π) := by
  constructor <;> intro x
  · have hf : Continuous (fun θ=>F (-θ)) := hcont.comp continuous_neg
    apply tendsto_nhds_unique_of_frequently_eq (hf.tendsto x) (hcont.tendsto x)
    exact (generic_phase_frequent x).mono fun θ hθ=>by rw [he _ (by simpa using hθ),he _ hθ,hE]
  · have hf : Continuous (fun θ=>F (θ+2*π)) := hcont.comp (continuous_id.add continuous_const)
    apply tendsto_nhds_unique_of_frequently_eq (hf.tendsto x) (hcont.tendsto x)
    exact (generic_phase_frequent x).mono fun θ hθ=>by rw [he _ (by simpa only [sin_add_two_pi] using hθ),he _ hθ,hper θ]

theorem phase_periodic {t : ℝ} (ht : 0<t) (A B r : ℝ) : Periodic (phaseQuadratic ht A B r) (2*π) := by
  intro δ
  simp only [phaseQuadratic,phasePair,cos_add_two_pi,sin_add_two_pi]

theorem angularMean_continuous {F : ℝ×ℝ → ℝ} (hc : Continuous F) :
    Continuous (fun x=>angularMean (fun θ=>F (x,θ))) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun x θ=>F (x,θ)) (μ:=MeasureTheory.volume) (by simpa only [Function.uncurry_apply_pair,Prod.mk.eta] using hc) 0 (2*π)).div_const _

end Petersen.DiagonalAxes
