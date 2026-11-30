import Petersen.SmoothFamilyBlocks
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! # Smooth Cartesian Schur blocks and uniform positivity -/

noncomputable section
namespace Petersen.MetricFamily

open Background Perturbation Matrix
open scoped ContDiff Manifold Matrix Topology
open Filter Set

local notation "T" => Background.Total
local notation "V₃" => Background.Vec

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
local notation "Smooth" => SmoothFn I

private theorem smooth_project {n v : M → V₃} (hn : Smooth n) (hv : Smooth v) :
    Smooth (fun m => tangentProjection (n m) (v m)) :=
  hv.sub ((smooth_dot hn hv).smul hn)

private theorem smooth_prescribed {t : ℝ} (ht : 0 < t) (a : Amplitudes)
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    {P : M → Petersen.Total} (hP : ContMDiff I totalModel ∞ P)
    {S : M → ℝ} (hs : Smooth S) {v w : M → T} (hv : Smooth v) (hw : Smooth w) :
    Smooth (fun m => prescribedTensor ht a f (S m) (P m) (v m) (w m)) := by
  let hA := Cheeger.ambientPoint_smooth.comp hP
  simp only [prescribedTensor_apply]
  exact (((smooth_metric ht hA hv hw).add (hs.mul (smooth_first ht a hA hv hw))).add
    ((hs.pow 2).mul (smooth_second ht a hA hv hw (hf.faa.comp hP) (hf.fbb.comp hP)
      (hf.fab.comp hP) (hf.ad.comp hP) (hf.bd.comp hP)))).add
    ((hs.pow 3).mul (smooth_third ht hA hv hw (hf.chi.comp hP)))

theorem smooth_base_entries (t c s : ℝ) (i j : Fin 3) :
    SmoothFn (𝓡 2) (fun p => baseMatrix t c s p i j) := by
  simp only [baseMatrix, LinearMap.BilinForm.toMatrix'_apply, baseTensor_apply]
  exact smooth_base _ _ _ Cheeger.point_smooth contMDiff_const contMDiff_const

theorem smooth_mixed_entries {t : ℝ} (ht : 0 < t) (a : Amplitudes)
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    {P : M → Petersen.Total} (hP : ContMDiff I totalModel ∞ P) {S : M → ℝ} (hs : Smooth S)
    (i j : Fin 3) : Smooth (fun m => mixedMatrix ht a f (S m) (P m) i j) := by
  simp_rw [← pair_single (mixedMatrix ht a f _ _) i j, mixedMatrix_pair]
  exact smooth_prescribed ht a hf hP hs contMDiff_const
    (contMDiff_const.prodMk_space (smooth_project
      (Cheeger.point_smooth.comp (contMDiff_snd.comp hP)) contMDiff_const))

private theorem smooth_vert_eval {t : ℝ} (ht : 0 < t) (a : Amplitudes)
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    {P : M → Petersen.Total} (hP : ContMDiff I totalModel ∞ P) {S : M → ℝ} (hs : Smooth S)
    {v w : M → V₃} (hv : Smooth v) (hw : Smooth w) :
    Smooth (fun m => Schur.pair (vertMatrix ht a f (S m) (P m)) (v m) (w m)) := by
  simp only [vertMatrix_pair]
  have hn := Cheeger.point_smooth.comp (contMDiff_snd.comp hP)
  exact (smooth_prescribed ht a hf hP hs (contMDiff_const.prodMk_space (smooth_project hn hv))
    (contMDiff_const.prodMk_space (smooth_project hn hw))).add ((smooth_dot hn hv).mul (smooth_dot hn hw))

theorem smooth_vert_entries {t : ℝ} (ht : 0 < t) (a : Amplitudes)
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    {P : M → Petersen.Total} (hP : ContMDiff I totalModel ∞ P) {S : M → ℝ} (hs : Smooth S)
    (i j : Fin 3) : Smooth (fun m => vertMatrix ht a f (S m) (P m) i j) := by
  simp_rw [← pair_single (vertMatrix ht a f _ _) i j]
  exact smooth_vert_eval ht a hf hP hs contMDiff_const contMDiff_const

end Fields

variable {t : ℝ} (ht : 0 < t) (a : Amplitudes) {f : Petersen.Total → CorrectionValues}

theorem vert_zero_positive (p : Petersen.Total) : Schur.StrictlyPositive (vertMatrix ht a f 0 p) := by
  intro v hv
  rw [vertMatrix_pair, prescribedTensor_apply]
  simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), add_zero]
  let n := Cheeger.point p.2
  by_cases hp : tangentProjection n v = 0
  · have hz : n ⬝ᵥ v ≠ 0 := by
      intro H
      rw [tangentProjection_apply, H, zero_smul, sub_zero] at hp
      exact hv hp
    change 0 < metric _ _ (0, tangentProjection n v) _ + (n ⬝ᵥ v) * _
    rw [hp]
    change 0 < metric _ _ 0 0 + _
    simpa only [Background.metric, Background.round, map_zero, Prod.fst_zero, Prod.snd_zero, dotProduct_zero,
      add_zero, zero_div, zero_add] using (mul_self_pos.mpr hz)
  · apply add_pos_of_pos_of_nonneg _ (mul_self_nonneg _)
    exact metric_positive _ _ _ fun he => hp (congrArg Prod.snd he)

/-- Compactness supplies a single parameter neighborhood for all points
and all unit vertical directions. -/
theorem eventually_vert_positive (hf : SmoothCorrections f) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p, Schur.StrictlyPositive (vertMatrix ht a f s p) := by
  let K := (Set.univ : Set Petersen.Total) ×ˢ Metric.sphere (0 : V₃) 1
  let eval (z : ℝ × (Petersen.Total × V₃)) :=
    Schur.pair (vertMatrix ht a f z.1 z.2.1) z.2.2 z.2.2
  have hc : Continuous eval := by
    let I := 𝓘(ℝ).prod (totalModel.prod 𝓘(ℝ,V₃))
    have h : SmoothFn I eval :=
      smooth_vert_eval ht a hf (contMDiff_fst.comp contMDiff_snd) contMDiff_fst
        (contMDiff_snd.comp contMDiff_snd) (contMDiff_snd.comp contMDiff_snd)
    exact h.continuous
  have hK : IsCompact K := isCompact_univ.prod (isCompact_sphere _ _)
  have hpos : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ K, 0 < eval (s,y) := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    apply (isOpen_lt continuous_const hc).mem_nhds
    exact vert_zero_positive ht a y.1 _ fun he => by
      change y.2 = 0 at he
      have h := hy.2
      simp [he] at h
  filter_upwards [hpos] with s hs p v hv
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h := hs (p, ‖v‖⁻¹ • v) ⟨mem_univ _, by simp [norm_smul, inv_mul_cancel₀ hn.ne']⟩
  change 0 < (‖v‖⁻¹ • v) ⬝ᵥ _ *ᵥ (‖v‖⁻¹ • v) at h
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (inv_nonneg.mpr hn.le)) (inv_nonneg.mpr hn.le)

end Petersen.MetricFamily
