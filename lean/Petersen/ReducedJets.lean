import Petersen.SliceComparison
import Petersen.UniformTaylor
import Petersen.CertificateJets
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Computing reduced derivatives on the first-order optimizing displacement -/

noncomputable section
open Filter Set Topology Asymptotics
open scoped ContDiff
namespace Petersen

/-- A remainder of order `m` has vanishing Taylor coefficients below `m`. -/
theorem jets_vanish_of_bound {f : ℝ → ℝ} {m : ℕ} (hf : ContDiff ℝ m f)
    (hrem : f =O[𝓝 0] fun s => s^m) (n : ℕ) (hn : n < m) :
    iteratedDeriv n f 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpoly (s : ℝ) : taylorWithinEval f n univ 0 s =
        (iteratedDeriv n f 0 / n.factorial)*s^n := by
      rw [taylor_within_apply, Finset.sum_range_succ]
      have hlo : ∑ k ∈ Finset.range n, ((k.factorial : ℝ)⁻¹ * (s-0)^k) •
          iteratedDerivWithin k f univ 0 = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkn := Finset.mem_range.mp hk
        simp [ih k hkn (hkn.trans hn)]
      rw [hlo]
      simp only [iteratedDerivWithin_univ, smul_eq_mul, zero_add, sub_zero]
      ring
    have hpe := taylor_isLittleO_univ (x₀ := 0) (n := n) (hf.of_le (by exact_mod_cast hn.le))
    simp only [sub_zero] at hpe
    have hsmall := hrem.trans_isLittleO (isLittleO_pow_pow hn)
    have hmono : (fun s : ℝ => (iteratedDeriv n f 0/n.factorial) * s^n) =o[𝓝 0] fun s => s^n := by
      simpa only [hpoly, sub_zero, sub_sub_cancel, Pi.sub_apply] using hsmall.sub hpe
    by_contra hne
    have hself := (isLittleO_const_mul_left_iff (div_ne_zero hne (by positivity))).mp hmono
    apply isLittleO_irrefl (l := 𝓝 (0:ℝ)) (f'' := fun s => s^n) _ hself
    have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
    exact ((hp.mono fun s hs => pow_ne_zero n (ne_of_gt hs)).frequently).filter_mono nhdsWithin_le_nhds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem reduced_jets_compare_four {u : ℝ × V → ℝ} (hu : ContDiff ℝ ∞ u)
    {φ ψ : ℝ → V} (hφ : ContDiff ℝ 4 φ) (hψ : ContDiff ℝ 4 ψ)
    (h₀ : ψ 0 = φ 0) (h₁ : deriv ψ 0 = deriv φ 0)
    (hstat : ∀ᶠ s in 𝓝 0, fderiv ℝ (fun z => u (s,z)) (φ s) = 0)
    (n : ℕ) (hn : n < 4) :
    iteratedDeriv n (fun s => u (s,ψ s)) 0 =
      iteratedDeriv n (fun s => u (s,φ s)) 0 := by
  have hlim : Tendsto ψ (𝓝 0) (𝓝 (φ 0)) := h₀ ▸ hψ.continuous.tendsto 0
  let U := fun s z => u (s,z)
  have hU (s : ℝ) : ContDiff ℝ ∞ (U s) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hH : ContinuousAt (fun q : ℝ × V => fderiv ℝ (fderiv ℝ (U q.1)) q.2) (0,φ 0) := by
    let N := fun q : ℝ × V => fderiv ℝ (U q.1) q.2
    have hN : ContDiff ℝ ∞ N := by
      apply ContDiff.fderiv (f := fun p z => u (p.1,z)) (g := Prod.snd)
      · exact hu.comp (contDiff_fst.fst.prodMk contDiff_snd)
      · exact contDiff_snd
      · simp
    have hh : ContDiff ℝ ∞ (fun q : ℝ × V => fderiv ℝ (fun z => N (q.1,z)) q.2) := by
      apply ContDiff.fderiv (f := fun p z => N (p.1,z)) (g := Prod.snd)
      · exact hN.comp (contDiff_fst.fst.prodMk contDiff_snd)
      · exact contDiff_snd
      · simp
    exact hh.continuous.continuousAt
  have hder : deriv (ψ - φ) 0 = 0 := by
    rw [deriv_sub (hψ.differentiable (by decide) 0) (hφ.differentiable (by decide) 0),h₁,sub_self]
  obtain ⟨L,_,hL⟩ := curve_linearization ((hψ.sub hφ).of_le (by decide))
  have hpos : ∀ᶠ s in 𝓝 0, ‖ψ s - φ s‖ ≤ L*s^2 := by
    simpa only [show deriv (fun s => ψ s - φ s) 0 = 0 from hder,Pi.sub_apply,h₀,hder,sub_self,smul_zero,sub_zero] using hL
  obtain ⟨K,hK⟩ := stationary_graph_comparison (u := U) (fun s => (hU s).of_le (by decide))
    hH hφ.continuous.continuousAt hlim hstat hpos
  let f := fun s => u (s,ψ s)
  let g := fun s => u (s,φ s)
  have hfs : ContDiff ℝ 4 f := (hu.of_le (by decide)).comp (contDiff_id.prodMk hψ)
  have hgs : ContDiff ℝ 4 g := (hu.of_le (by decide)).comp (contDiff_id.prodMk hφ)
  have hbig : (f-g) =O[𝓝 (0:ℝ)] fun s => s^4 := by
    refine isBigO_iff.mpr ⟨K,?_⟩
    filter_upwards [hK] with s hs
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ s^4 by positivity), Pi.sub_apply] using hs
  have hv := jets_vanish_of_bound (hfs.sub hgs) hbig n hn
  exact sub_eq_zero.mp ((iteratedDeriv_sub (hfs.contDiffAt.of_le (by exact_mod_cast hn.le))
    (hgs.contDiffAt.of_le (by exact_mod_cast hn.le))).symm.trans hv)

/-- A finite-order smooth germ of a parameter curve has a global representative
of the same order. This allows the stationary graph supplied by the local
implicit function theorem to be used in the compact Taylor estimates. -/
theorem curve_germ_extension {f : ℝ → V} {n : ℕ} (hf : ContDiffAt ℝ n f 0) :
    ∃ g : ℝ → V, ContDiff ℝ n g ∧ g =ᶠ[𝓝 0] f := by
  obtain ⟨r,hr,hrf⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hf.eventually (by simp))
  let b : ContDiffBump (0:ℝ) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun x => b x • f x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.closedBall (0:ℝ) r
    · exact b.contDiff.contDiffAt.smul (hrf hx)
    · apply (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq
      filter_upwards [(Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx)] with y hy
      rw [b.zero_of_le_dist (by exact le_of_not_ge hy),zero_smul]
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [show b x = 1 from hx]

/-- A curve with the same initial position and velocity as a stationary
normal graph computes all the same reduced coefficients through order three. -/
theorem reduced_jets_compare {u : ℝ × V → ℝ} (hu : ContDiff ℝ ∞ u)
    {φ ψ : ℝ → V} (hφ : ContDiffAt ℝ 4 φ 0) (hψ : ContDiffAt ℝ 4 ψ 0)
    (h₀ : ψ 0 = φ 0) (h₁ : deriv ψ 0 = deriv φ 0)
    (hstat : ∀ᶠ s in 𝓝 0, fderiv ℝ (fun z => u (s,z)) (φ s) = 0)
    (n : ℕ) (hn : n < 4) :
    iteratedDeriv n (fun s => u (s,ψ s)) 0 =
      iteratedDeriv n (fun s => u (s,φ s)) 0 := by
  obtain ⟨g,hg,hgf⟩ := curve_germ_extension (n := 4) hφ
  obtain ⟨k,hk,hkp⟩ := curve_germ_extension (n := 4) hψ
  have hstat' : ∀ᶠ s in 𝓝 0, fderiv ℝ (fun z => u (s,z)) (g s) = 0 := by
    filter_upwards [hgf,hstat] with s he hs
    rwa [he]
  have he := reduced_jets_compare_four hu hg hk
    (hkp.eq_of_nhds.trans (h₀.trans hgf.eq_of_nhds.symm))
    (hkp.deriv_eq.trans (h₁.trans hgf.deriv_eq.symm)) hstat' n hn
  have hcomp {a b : ℝ → V} (hab : a =ᶠ[𝓝 0] b) :
      (fun x => u (x,a x)) =ᶠ[𝓝 0] fun x => u (x,b x) :=
    hab.mono fun x hx => congrArg (fun v => u (x,v)) hx
  exact ((hcomp hkp).iteratedDeriv_eq n).symm.trans (he.trans ((hcomp hgf).iteratedDeriv_eq n))

/-- A stationary graph need only exist smoothly near the unperturbed point. -/
theorem reduced_jets_on_line_at {u : ℝ × V → ℝ} (hu : ContDiff ℝ ∞ u)
    {φ : ℝ → V} (hφ : ContDiffAt ℝ 4 φ 0)
    (hstat : ∀ᶠ s in 𝓝 0, fderiv ℝ (fun z => u (s,z)) (φ s) = 0)
    (n : ℕ) (hn : n < 4) :
    iteratedDeriv n (fun s => u (s,φ 0 + s • deriv φ 0)) 0 =
      iteratedDeriv n (fun s => u (s,φ s)) 0 := by
  have hl : ContDiff ℝ 4 (fun s : ℝ => φ 0 + s • deriv φ 0) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  apply reduced_jets_compare hu hφ hl.contDiffAt (by simp) _ hstat n hn
  simpa using ((hasDerivAt_const 0 (φ 0)).add
    ((hasDerivAt_id (0:ℝ)).smul_const (deriv φ 0))).deriv


theorem reduced_jets_on_line {u : ℝ × V → ℝ} (hu : ContDiff ℝ ∞ u)
    {φ : ℝ → V} (hφ : ContDiff ℝ ∞ φ)
    (hstat : ∀ᶠ s in 𝓝 0, fderiv ℝ (fun z => u (s,z)) (φ s) = 0)
    (n : ℕ) (hn : n < 4) :
    iteratedDeriv n (fun s => u (s,φ 0 + s • deriv φ 0)) 0 =
      iteratedDeriv n (fun s => u (s,φ s)) 0 :=
  reduced_jets_on_line_at hu (hφ.contDiffAt.of_le (by decide)) hstat n hn

end Petersen
