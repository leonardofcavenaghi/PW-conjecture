import Petersen.AxisGraphFirst
import Petersen.IntrinsicAxisMinimum

/-! # Strict positivity on the two generic fixed-base test neighborhoods -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Filter Topology Metric Set
open scoped ContDiff

private theorem positive_of_scalar_jets {f : ℝ → ℝ} (hf : ContDiffAt ℝ 4 f 0)
    (h₀ : f 0=0) (h₁ : deriv f 0=0) (h₂ : iteratedDeriv 2 f 0=0) (h₃ : 0 < iteratedDeriv 3 f 0) :
    ∀ᶠ s in 𝓝[>] 0, 0 < f s := by
  obtain ⟨g,hg,hgf⟩ := curve_germ_extension hf
  let C := iteratedDeriv 3 f 0 / 6
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ _ : Unit, 0 < g s := by
    have hcont : Continuous (fun p : ℝ × Unit => iteratedDeriv 4 g p.1) :=
      (hg.continuous_iteratedDeriv (m := 4) (by decide)).comp continuous_fst
    apply reduced_positive_of_jets (Z := Unit) (u := fun s _ => g s) (r := 1) (Q := fun _ => 0) (C := fun _ => C)
      (by norm_num) (fun _ _ _ => hg.contDiffAt) hcont.continuousOn continuous_const continuous_const
      (fun _ => le_rfl) (fun _ _ => div_pos h₃ (by norm_num))
    · exact fun _ => hgf.eq_of_nhds.trans h₀
    · intro _
      simpa only [iteratedDeriv_one] using hgf.deriv_eq.trans h₁
    · intro _
      rw [hgf.iteratedDeriv_eq,h₂,mul_zero]
    · intro _
      rw [hgf.iteratedDeriv_eq]
      dsimp only [C]
      ring
  filter_upwards [he,hgf.filter_mono nhdsWithin_le_nhds] with q hq hval
  exact hval ▸ hq ()

/-- For every generic phase the pure axial deformation gives positive
curvature throughout a ball of planes at that base point for all sufficiently
small positive parameters. The radius and parameter interval may depend on
the phase and test. -/
theorem axialGraph_positive {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝[>] (0:ℝ), ∀ v ∈ closedBall 0 r, 0 < axialGraph ax c s q v := by
  obtain ⟨φ,r,hr,h₀,hsm,hm,_,h₂,h₃⟩ := axial_minimum_jets h ax
  obtain ⟨u,hu,he⟩ := axialGraph_extension h ax
  let f q := axialGraph ax c s q (φ q)
  have hf : ContDiffAt ℝ 4 f 0 := ((hu.contDiffAt.comp 0 (contDiffAt_id.prodMk hsm)).of_le (by decide)).congr_of_eventuallyEq
    (he.mono fun q hq => (hq (φ q)).symm)
  have hf₀ : f 0 = 0 := by
    dsimp only [f]; rw [h₀]
    exact graph_background_zero h ax
  have hp := positive_of_scalar_jets hf hf₀ (axialGraph_first h ax (hsm.differentiableAt (by simp)) h₀)
    (by dsimp [f];linarith only [h₂]) (by dsimp [f];linarith only [h₃])
  refine ⟨r,hr,?_⟩
  filter_upwards [hp,hm.filter_mono nhdsWithin_le_nhds] with q hq hmin v hv
  exact hq.trans_le (hmin.2 hv)

end Petersen.Certificate.BackgroundJets
