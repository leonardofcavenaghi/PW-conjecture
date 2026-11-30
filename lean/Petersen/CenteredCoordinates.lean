import Petersen.CenteredRotation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A smooth coordinate representative of the centered sphere rotations -/

noncomputable section
open Manifold Filter Topology Set
open scoped ContDiff
namespace Petersen.RotationExpansion
open SphereChart FlatCoordinates
local instance : Fact (Module.finrank ℝ Cheeger.E₃ = 2+1) := ⟨by simp⟩
local notation "T" => Background.Total
local notation "V" => Background.Vec

theorem smooth_extension {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] (f : E → W) (x : E)
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : E → W, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,hrf⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun y => b y • f y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.closedBall x r
    · exact b.contDiff.contDiffAt.smul (hrf hy)
    · apply (contDiffAt_const (c := (0:W))).congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
      simp [b.zero_of_le_dist (by exact le_of_not_ge hz)]
  · filter_upwards [b.eventuallyEq_one] with z hz
    simp [show b z = 1 from hz]

private def psi (p : Total) : E₄ → Total := (extChartAt totalModel p).symm

private theorem psi_zero (p : Total) : psi p 0 = p := by
  rw [psi,← center_eq_zero p]
  exact extChartAt_to_inv p

private theorem psi_inv (p : Total) : (fun y => extChartAt totalModel p (psi p y)) =ᶠ[𝓝 0] id := by
  have hz : (0:E₄) ∈ (extChartAt totalModel p).target := center_eq_zero p ▸ mem_extChartAt_target p
  have hopen : IsOpen (extChartAt totalModel p).target := isOpen_extChartAt_target p
  filter_upwards [hopen.mem_nhds hz] with y hy
  exact (extChartAt totalModel p).right_inv hy

/-- A single globally smooth coordinate representative suffices simultaneously
for all sufficiently small parameters. Its germ is the centered rotation. -/
theorem centered_coordinate_germ {L : T → V} (hL : ContDiff ℝ ∞ L) (p : Total) :
    ∃ F : ℝ × E₄ → E₄, ContDiff ℝ ∞ F ∧
      (∀ᶠ s in 𝓝 0, F (s,0) = 0 ∧
        (fun y => (extChartAt totalModel p).symm (F (s,y))) =ᶠ[𝓝 0]
          fun y => centered L p s ((extChartAt totalModel p).symm y)) ∧
      fderiv ℝ (fun y => F (0,y)) 0 = ContinuousLinearMap.id ℝ E₄ := by
  let K := fun r : ℝ × E₄ => centered L p r.1 (psi p r.2)
  let C := extChartAt totalModel p
  have hK : ContMDiff 𝓘(ℝ,ℝ × E₄) totalModel ∞ K := (centered_joint hL p).comp
    (contDiff_fst.contMDiff.prodMk ((inverseChart_smooth p).comp contDiff_snd.contMDiff))
  have h₀ : K 0 = p := by change centered L p 0 (psi p 0) = p; rw [centered_zero,psi_zero]
  have hdom : ∀ᶠ r in 𝓝 (0 : ℝ × E₄), K r ∈ C.source :=
    hK.continuous.continuousAt.tendsto.eventually <| (isOpen_extChartAt_source (I := totalModel) p).mem_nhds
      (by rw [h₀]; exact mem_extChartAt_source p)
  have hsm : ∀ᶠ r in 𝓝 (0 : ℝ × E₄), ContDiffAt ℝ ∞ (C ∘ K) r := hdom.mono fun r hr =>
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (I := totalModel) (n := ∞) (by rwa [←extChartAt_source (I := totalModel) p])).comp r (hK r))
  obtain ⟨F,hF,he⟩ := smooth_extension (C ∘ K) 0 hsm
  have hcom : ∀ᶠ r in 𝓝 (0 : ℝ × E₄), F r = C (K r) ∧ C.symm (F r) = K r := by
    filter_upwards [hdom,he] with r hr heq
    have heq' : F r = C (K r) := heq
    exact ⟨heq',heq' ▸ C.left_inv hr⟩
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hcom
  refine ⟨F,hF,?_,?_⟩
  · filter_upwards [hU] with s hs
    constructor
    · have h := (hUW (mk_mem_prod hs (mem_of_mem_nhds hW))).1
      change F (s,0) = C (centered L p s (psi p 0)) at h
      simpa only [psi_zero,centered_fixed,C,center_eq_zero] using h
    · filter_upwards [hW] with y hy
      exact (hUW (mk_mem_prod hs hy)).2
  · have hslice : (fun y => F (0,y)) =ᶠ[𝓝 0] id := by
      filter_upwards [hW,psi_inv p] with y hy hpsi
      have h := (hUW (mk_mem_prod (mem_of_mem_nhds hU) hy)).1
      change F (0,y) = C (centered L p 0 (psi p y)) at h
      exact (by simpa only [centered_zero] using h : F (0,y) = C (psi p y)) |>.trans hpsi
    exact hslice.fderiv_eq.trans fderiv_id

end Petersen.RotationExpansion
