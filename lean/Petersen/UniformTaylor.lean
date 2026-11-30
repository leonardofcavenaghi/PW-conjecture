import Petersen.Reduction
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Ring

/-! # The uniform Taylor remainder in Proposition 4.1 -/

noncomputable section
open Filter Set Topology
namespace Petersen

/-- Compactness makes the fourth-order Taylor error uniform in the zero plane.
Only parameter derivatives on a neighborhood of the interval are needed. -/
theorem uniform_cubic_remainder {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {r : ℝ} (hr : 0 < r) {u : ℝ → Z → ℝ}
    (hs : ∀ z, ∀ x ∈ Icc 0 r, ContDiffAt ℝ 4 (fun s => u s z) x)
    (h₄ : ContinuousOn (fun p : ℝ × Z => iteratedDeriv 4 (fun s => u s p.2) p.1)
      (Icc 0 r ×ˢ univ))
    {Q C : Z → ℝ} (h₀ : ∀ z, u 0 z = 0)
    (h₁ : ∀ z, iteratedDeriv 1 (fun s => u s z) 0 = 0)
    (h₂ : ∀ z, iteratedDeriv 2 (fun s => u s z) 0 = 2 * Q z)
    (h₃ : ∀ z, iteratedDeriv 3 (fun s => u s z) 0 = 6 * C z) :
    ∃ K : ℝ, ∀ s ∈ Icc 0 r, ∀ z,
      |u s z - (s^2 * Q z + s^3 * C z)| ≤ K * s^4 := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := Z))).bddAbove_image h₄.norm
  refine ⟨M / 6, ?_⟩
  intro s hsI z
  let f := fun t => u t z
  have hd {n : ℕ} (hn : n ≤ 4) {x : ℝ} (hx : x ∈ Icc 0 r) :
      iteratedDerivWithin n f (Icc 0 r) x = iteratedDeriv n f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hr)
      ((hs z x hx).of_le (by exact_mod_cast hn)) hx
  have hbound : ∀ x ∈ Icc 0 r, ‖iteratedDerivWithin 4 f (Icc 0 r) x‖ ≤ M := by
    intro x hx
    rw [hd (by decide) hx]
    exact hM ⟨(x,z), mk_mem_prod hx (mem_univ z), rfl⟩
  have he := taylor_mean_remainder_bound (f := f) (n := 3) (C := M) (x := s) hr.le
    (fun x hx => (hs z x hx).contDiffWithinAt) hsI hbound
  have hz : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  have ht : taylorWithinEval f 3 (Icc 0 r) 0 s = s^2 * Q z + s^3 * C z := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, sub_zero, smul_eq_mul]
    rw [hd (n := 1) (by decide) hz, hd (n := 2) (by decide) hz, hd (n := 3) (by decide) hz]
    dsimp only [f]
    rw [h₀, h₁, h₂, h₃]
    norm_num [Nat.factorial]
    ring
  rw [ht, Real.norm_eq_abs] at he
  convert he using 1
  norm_num [Nat.factorial]
  ring

/-- The vanishing and sign of the first three jets suffice for positivity
under the smoothness and compactness hypotheses of the uniform estimate. -/
theorem reduced_positive_of_jets {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {r : ℝ} (hr : 0 < r) {u : ℝ → Z → ℝ}
    (hs : ∀ z, ∀ x ∈ Icc 0 r, ContDiffAt ℝ 4 (fun s => u s z) x)
    (h₄ : ContinuousOn (fun p : ℝ × Z => iteratedDeriv 4 (fun s => u s p.2) p.1)
      (Icc 0 r ×ˢ univ))
    {Q C : Z → ℝ} (hQ : Continuous Q) (hC : Continuous C)
    (hQ₀ : ∀ z, 0 ≤ Q z) (hC₀ : ∀ z, Q z = 0 → 0 < C z)
    (h₀ : ∀ z, u 0 z = 0) (h₁ : ∀ z, iteratedDeriv 1 (fun s => u s z) 0 = 0)
    (h₂ : ∀ z, iteratedDeriv 2 (fun s => u s z) 0 = 2 * Q z)
    (h₃ : ∀ z, iteratedDeriv 3 (fun s => u s z) 0 = 6 * C z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z, 0 < u s z := by
  obtain ⟨K,hK⟩ := uniform_cubic_remainder hr hs h₄ h₀ h₁ h₂ h₃
  apply reduced_positive hQ hC hQ₀ hC₀ (K := K)
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds] with s hpos hlt
  intro z
  have h := (abs_le.mp (hK s ⟨le_of_lt hpos, le_of_lt hlt⟩ z)).1
  linarith

end Petersen
