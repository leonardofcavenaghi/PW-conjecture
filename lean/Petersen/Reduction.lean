import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Positivity of the reduced curvature (Proposition 4.1)

Here `Z` is the compact family of background zero planes. The geometric
input is a uniform fourth-order remainder bound at the stationary graph.
-/

open Filter Set Topology

namespace Petersen

/-- The compactness step works even when the cubic coefficient changes sign.
It only needs to be positive where the quadratic coefficient vanishes. -/
theorem reduced_positive {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {Q C : Z → ℝ} (hQ : Continuous Q) (hC : Continuous C)
    (hQ₀ : ∀ z, 0 ≤ Q z) (hC₀ : ∀ z, Q z = 0 → 0 < C z)
    {u : ℝ → Z → ℝ} {K : ℝ}
    (hTaylor : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z,
      s ^ 2 * Q z + s ^ 3 * C z - K * s ^ 4 ≤ u s z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z, 0 < u s z := by
  let A (p : ℝ × Z) := Q p.2 + p.1 * (C p.2 - K * p.1)
  let B (p : ℝ × Z) := C p.2 - K * p.1
  have hB : Continuous B := (hC.comp continuous_snd).sub (continuous_const.mul continuous_fst)
  have hA : Continuous A := (hQ.comp continuous_snd).add (continuous_fst.mul hB)
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ z ∈ (univ : Set Z),
      0 < A (s, z) ∨ 0 < B (s, z) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    rcases (hQ₀ z).eq_or_lt with hz | hz
    · have hb : 0 < B (0,z) := by simpa [B] using hC₀ z hz.symm
      filter_upwards [(isOpen_lt continuous_const hB).mem_nhds hb] with _ h using Or.inr h
    · have ha : 0 < A (0,z) := by simpa [A] using hz
      filter_upwards [(isOpen_lt continuous_const hA).mem_nhds ha] with _ h using Or.inl h
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin, hTaylor]
    with s hnear hs ht
  intro z
  have hs' : 0 < s := hs
  have ha : 0 < A (s,z) := by
    rcases hnear z (mem_univ _) with ha | hb
    · exact ha
    · exact add_pos_of_nonneg_of_pos (hQ₀ z) (mul_pos hs' hb)
  have hp := mul_pos (sq_pos_of_pos hs') ha
  dsimp [A] at hp
  linarith only [ht z, hp]

/-- Transfer positivity from the minimum in each normal slice to all planes,
using the background positive lower bound outside the tubular neighborhood. -/
theorem positive_of_slice_minima {N Z : Type*} {u : ℝ → N → ℝ} {m : ℝ → Z → ℝ}
    {tube : Set N} (hm : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z, 0 < m s z)
    (hmin : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p ∈ tube, ∃ z, m s z ≤ u s p)
    (hout : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p ∉ tube, 0 < u s p) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p, 0 < u s p := by
  filter_upwards [hm, hmin, hout] with s hs hmin hout
  intro p
  by_cases hp : p ∈ tube
  · obtain ⟨z, hz⟩ := hmin p hp
    exact lt_of_lt_of_le (hs z) hz
  · exact hout p hp

end Petersen
