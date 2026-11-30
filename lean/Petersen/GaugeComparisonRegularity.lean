import Petersen.GaugeComparisonGraph
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Smooth representatives of the curvature in a neighborhood of the reference parameter -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen.GaugeComparison
set_option maxHeartbeats 1300000

private theorem time_expr (e : Expression) {G : Family} (hg : ContDiff ℝ ∞ G) (x : E₄) :
    ContDiff ℝ ∞ (fun s => e.spatial (slice G s) x) := by
  simp only [e.eval_slice hg]
  exact (e.smooth hg).comp (contDiff_id.prodMk contDiff_const)

private theorem space1 {G : Family} (hg : ContDiff ℝ ∞ G) (x : E₄) :
    ContDiff ℝ ∞ (fun s => fderiv ℝ (spatialField G s) x) := by
  apply (contDiff_clm_apply_iff (𝕜 := ℝ) (D := ℝ) (E := E₄) (F := GaugeComparison.Form)).mpr; intro a
  apply (contDiff_clm_apply_iff (𝕜 := ℝ) (D := ℝ) (E := E₄) (F := E₄ →L[ℝ] ℝ)).mpr; intro b
  apply (contDiff_clm_apply_iff (𝕜 := ℝ) (D := ℝ) (E := E₄) (F := ℝ)).mpr; intro c
  simp_rw [← direction_entry (spatial_smooth hg _)]
  exact time_expr (.space a (.entry b c)) hg x

private theorem space2 {G : Family} (hg : ContDiff ℝ ∞ G) (x : E₄) :
    ContDiff ℝ ∞ (fun s => fderiv ℝ (fderiv ℝ (spatialField G s)) x) := by
  apply (contDiff_clm_apply_iff (𝕜 := ℝ) (D := ℝ) (E := E₄) (F := E₄ →L[ℝ] GaugeComparison.Form)).mpr; intro a
  apply (contDiff_clm_apply_iff (𝕜 := ℝ) (D := ℝ) (E := E₄) (F := GaugeComparison.Form)).mpr; intro b
  apply (contDiff_clm_apply_iff (𝕜 := ℝ) (D := ℝ) (E := E₄) (F := E₄ →L[ℝ] ℝ)).mpr; intro c
  apply (contDiff_clm_apply_iff (𝕜 := ℝ) (D := ℝ) (E := E₄) (F := ℝ)).mpr; intro d
  simp_rw [← direction₂_entry (spatial_smooth hg _)]
  exact time_expr (.space a (.space b (.entry c d))) hg x

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
private abbrev P := ℝ × V

private theorem gamma_joint {G : Family} (hg : ContDiff ℝ ∞ G) (x : E₄)
    {a b c : P (V := V) → E₄} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun p => christoffel (slice G p.1) x (a p) (b p) (c p)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × V => (direction _ (fun y => spatialField G p.1 y _ _) x +
    direction _ (fun y => spatialField G p.1 y _ _) x - direction _ (fun y => spatialField G p.1 y _ _) x)/2)
  simp_rw [direction_entry (spatial_smooth hg _)]
  have h (u v w : P (V := V) → E₄) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
      ContDiff ℝ ∞ (fun p => fderiv ℝ (spatialField G p.1) x (u p) (v p) (w p)) :=
    (((((space1 hg x).comp contDiff_fst).clm_apply (F := E₄) (G := GaugeComparison.Form) hu).clm_apply hv).clm_apply hw)
  exact (((h _ _ _ ha hb hc).add (h _ _ _ hb ha hc)).sub (h _ _ _ hc ha hb)).div_const 2

private theorem principal_joint {G : Family} (hg : ContDiff ℝ ∞ G) (x : E₄)
    {a b : P (V := V) → E₄} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun p => principalCurvature (slice G p.1) x (a p) (b p)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × V => direction _ (direction _ (fun y => spatialField G p.1 y _ _)) x -
    (direction _ (direction _ (fun y => spatialField G p.1 y _ _)) x +
     direction _ (direction _ (fun y => spatialField G p.1 y _ _)) x)/2)
  simp_rw [direction₂_entry (spatial_smooth hg _)]
  have h (a b c d : P (V := V) → E₄) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
      (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
      ContDiff ℝ ∞ (fun p => fderiv ℝ (fderiv ℝ (spatialField G p.1)) x (a p) (b p) (c p) (d p)) :=
    (((((space2 hg x).comp contDiff_fst).clm_apply (F := E₄) (G := E₄ →L[ℝ] GaugeComparison.Form) ha).clm_apply
      (F := E₄) (G := GaugeComparison.Form) hb).clm_apply hc).clm_apply hd
  exact (h _ _ _ _ ha hb ha hb).sub (((h _ _ _ _ ha ha hb hb).add (h _ _ _ _ hb hb ha ha)).div_const 2)

theorem graph_smooth_germ {G : Family} (hg : ContDiff ℝ ∞ G) (x X Y : E₄) (A B : V →L[ℝ] E₄)
    (hn : (metricMatrix (slice G 0) x).det ≠ 0) :
    ∃ u : ℝ × V → ℝ, ContDiff ℝ ∞ u ∧ ∀ᶠ s in 𝓝 0, ∀ z, u (s,z) = graphCurvature G x X Y A B (s,z) := by
  have ha₀ (i j : FrameIndex) : ContDiff ℝ ∞ (fun s => metricMatrix (slice G s) x i j) :=
    ((hg.comp (contDiff_id.prodMk (contDiff_const (c := x)))).clm_apply contDiff_const).clm_apply contDiff_const
  have hd := (det_smooth ha₀).continuous
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hd.continuousAt.eventually_ne hn)
  let bump : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let J (i j : FrameIndex) (s : ℝ) := bump s * (metricMatrix (slice G s) x)⁻¹ i j
  have hJ (i j : FrameIndex) : ContDiff ℝ ∞ (J i j) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases h : s ∈ Metric.closedBall (0:ℝ) r
    · exact bump.contDiff.contDiffAt.mul (inverse_smooth_at hg s x (hball h) i j)
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
      simp [J,bump.zero_of_le_dist (by exact le_of_not_ge hy)]
  let a := fun p : ℝ × V => affine X A p.2
  let b := fun p : ℝ × V => affine Y B p.2
  have ha : ContDiff ℝ ∞ a := (affine_smooth _ _).comp contDiff_snd
  have hb : ContDiff ℝ ∞ b := (affine_smooth _ _).comp contDiff_snd
  let C := fun (u v : ℝ × V → E₄) (i : FrameIndex) (p : ℝ × V) =>
    christoffel (slice G p.1) x (u p) (v p) (coordBasis i)
  refine ⟨fun p => principalCurvature (slice G p.1) x (a p) (b p) +
    ∑ i, ∑ j, J i j p.1 * (C a b i p*C a b j p-C a a i p*C b b j p), ?_, ?_⟩
  · exact (principal_joint hg x ha hb).add <| ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((hJ i j).comp contDiff_fst).mul (((gamma_joint hg x ha hb contDiff_const).mul
        (gamma_joint hg x ha hb contDiff_const)).sub ((gamma_joint hg x ha ha contDiff_const).mul
        (gamma_joint hg x hb hb contDiff_const)))
  · filter_upwards [bump.eventuallyEq_one] with s hs
    intro z
    simp [J,show bump s = 1 from hs,C,a,b,graphCurvature,coordinateCurvature]

end Petersen.GaugeComparison
