import Petersen.UniformTaylor
import Petersen.CenteredCoordinates

/-! # Uniform local positivity from the signs of the first nonzero reduced jets -/

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace Petersen

/-- Time derivatives of a scalar field with auxiliary parameters. -/
def partialTime {V : Type*} (n : ℕ) (m : ℝ × V → ℝ) (p : ℝ × V) :=
  iteratedDeriv n (fun q => m (q,p.2)) p.1

private theorem partialTime_contDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × V → ℝ} (n k : ℕ) (hf : ContDiff ℝ (n+k : ℕ) f) :
    ContDiff ℝ k (partialTime n f) := by
  induction n generalizing k with
  | zero =>
    simpa only [partialTime,iteratedDeriv_zero,Prod.mk.eta,Nat.zero_add] using hf
  | succ n IH =>
    have hsum : n+(k+1)=(n+1)+k := by omega
    have hprev := IH (k+1) (hsum ▸ hf)
    have he : partialTime (n+1) f = fun p : ℝ × V => fderiv ℝ (partialTime n f) p (1,0) := by
      funext p
      unfold partialTime
      rw [iteratedDeriv_succ]
      change deriv (fun q => partialTime n f (q,p.2)) p.1 = _
      exact (((hprev.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv)
    rw [he]
    exact (hprev.fderiv_right (m:=k) (by simp)).clm_apply contDiff_const

/-- Positivity of a higher derivative throughout an interval gives strict
positivity one order lower when that lower derivative starts nonnegative. -/
private theorem positive_predecessor {f : ℝ → ℝ} {r : ℝ} (n : ℕ)
    (hc : Continuous (iteratedDeriv n f)) (hstart : 0 ≤ iteratedDeriv n f 0)
    (hpos : ∀ x ∈ Ioo 0 r, 0 < iteratedDeriv (n+1) f x) :
    ∀ x ∈ Ioc 0 r, 0 < iteratedDeriv n f x := by
  intro x hx
  have hi : StrictMonoOn (iteratedDeriv n f) (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 x) hc.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    simpa only [iteratedDeriv_succ] using hpos y ⟨hy.1,hy.2.trans_le hx.2⟩
  exact hstart.trans_lt (hi (left_mem_Icc.mpr hx.1.le) (right_mem_Icc.mpr hx.1.le) hx.1)

private theorem positive_on_interval {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {r : ℝ} (hr : 0<r)
    (h₀ : f 0=0) (h₁ : iteratedDeriv 1 f 0=0) (h₂ : 0 ≤ iteratedDeriv 2 f 0)
    (hs : (∀ x∈Ioo 0 r, 0 < iteratedDeriv 2 f x) ∨ ∀ x∈Ioo 0 r, 0 < iteratedDeriv 3 f x) : 0<f r := by
  have hd₂ : ∀ x∈Ioo 0 r, 0 < iteratedDeriv 2 f x := by
    obtain h | h := hs
    · exact h
    · have he := positive_predecessor 2 (hf.continuous_iteratedDeriv (m:=2) (by decide)) h₂ h
      exact fun x hx => he x ⟨hx.1,hx.2.le⟩
  have hd₁ := positive_predecessor 1 (hf.continuous_iteratedDeriv (m:=1) (by decide)) h₁.ge hd₂
  exact positive_predecessor 0 (hf.continuous_iteratedDeriv (m:=0) (by decide)) (by simpa using h₀.ge)
    (fun x hx => hd₁ x ⟨hx.1,hx.2.le⟩) r ⟨hr,le_rfl⟩

/-- If the quadratic coefficient is nonnegative on the valid parameters
near the center, and its vanishing there forces a strictly positive cubic
coefficient at the center, positivity is uniform in a whole local parameter
neighborhood. Only the valid parameters must have vanishing lower jets. -/
theorem local_positive_of_reduced_jets {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℝ × V → ℝ} {p : V} {D : Set V} (hp : p∈D)
    (hm : ContDiffAt ℝ 3 m (0,p))
    (hj : ∀ᶠ y in 𝓝 p, y∈D → m (0,y)=0 ∧ partialTime 1 m (0,y)=0 ∧ 0≤partialTime 2 m (0,y))
    (hc : partialTime 2 m (0,p)=0 → 0<partialTime 3 m (0,p)) :
    ∃ W ∈ 𝓝 p, ∀ᶠ q in 𝓝 (0:ℝ), 0<q → ∀ y∈W, y∈D → 0<m (q,y) := by
  obtain ⟨R,hR,hRm⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hm.eventually (by simp))
  let b : ContDiffBump ((0:ℝ),p) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  let f : ℝ × V → ℝ := fun v => b v • m v
  have hf : ContDiff ℝ 3 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ closedBall ((0:ℝ),p) R
    · exact b.contDiff.contDiffAt.smul (hRm hx)
    · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
      simp [f,b.zero_of_le_dist (by exact le_of_not_ge hz)]
  have he : f =ᶠ[𝓝 ((0:ℝ),p)] m := by
    filter_upwards [b.eventuallyEq_one] with v hv
    simp [f,show b v=1 from hv]
  obtain ⟨U,hU,B,hB,hUB⟩ := mem_nhds_prod_iff.mp he
  have ht (y) (hy : y∈B) : (fun s => f (s,y)) =ᶠ[𝓝 0] fun s => m (s,y) := by
    filter_upwards [hU] with s hs
    exact hUB (mk_mem_prod hs hy)
  have hpB := mem_of_mem_nhds hB
  have hJ (n) (y) (hy : y∈B) : partialTime n f (0,y)=partialTime n m (0,y) := (ht y hy).iteratedDeriv_eq n
  have h₂ : 0≤partialTime 2 f (0,p) := (hJ 2 p hpB).symm ▸ (hj.self_of_nhds hp).2.2
  have hsign : ∀ᶠ v in 𝓝 ((0:ℝ),p), 0<partialTime (if 0<partialTime 2 f (0,p) then 2 else 3) f v := by
    by_cases h : 0<partialTime 2 f (0,p)
    · simp only [if_pos h]
      exact (partialTime_contDiff 2 1 hf).continuous.continuousAt (lt_mem_nhds h)
    · simp only [if_neg h]
      have hz := le_antisymm (le_of_not_gt h) h₂
      have h₃ : 0<partialTime 3 f (0,p) := (hJ 3 p hpB) ▸ hc ((hJ 2 p hpB).symm.trans hz)
      exact (partialTime_contDiff 3 0 hf).continuous.continuousAt (lt_mem_nhds h₃)
  obtain ⟨I,hI,J,hj',hIJ⟩ := mem_nhds_prod_iff.mp hsign
  obtain ⟨r,hr,hir⟩ := Metric.nhds_basis_ball.mem_iff.mp (inter_mem hU hI)
  obtain ⟨W,hW,hWj⟩ := eventually_iff_exists_mem.mp hj
  refine ⟨W ∩ B ∩ J,inter_mem (inter_mem hW hB) hj',?_⟩
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with q hq hpos y hy hyD
  have hi (s) (hs : s∈Ioo 0 q) : s∈I := (hir (by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs.1]
    exact hs.2.trans (by simpa [mem_ball,Real.dist_eq,abs_of_pos hpos] using hq))).2
  obtain ⟨h₀,h₁,h₂'⟩ := hWj _ hy.1.1 hyD
  rw [←(show f (q,y)=m (q,y) from hUB (mk_mem_prod (hir hq).1 hy.1.2))]
  apply positive_on_interval (hf.comp (contDiff_id.prodMk contDiff_const)) hpos
    ((ht _ hy.1.2).eq_of_nhds.trans h₀) ((hJ 1 y hy.1.2).trans h₁)
    (by change 0≤partialTime 2 f (0,y); rwa [hJ 2 y hy.1.2])
  by_cases h : 0<partialTime 2 f (0,p)
  · exact Or.inl fun s hs => by simpa only [if_pos h] using hIJ (mk_mem_prod (hi s hs) hy.2)
  · exact Or.inr fun s hs => by simpa only [if_neg h] using hIJ (mk_mem_prod (hi s hs) hy.2)

end Petersen
