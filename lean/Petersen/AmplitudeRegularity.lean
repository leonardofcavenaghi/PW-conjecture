import Petersen.AmplitudeScaling

/-! # Joint regularity of the Schur metric in all four amplitudes -/

noncomputable section
namespace Petersen.MetricFamily
open Perturbation Background Matrix Filter Topology Manifold Set
open scoped ContDiff Matrix
local notation "T" => Background.Total
local notation "V" => Background.Vec

section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
local notation "Smooth" => SmoothFn I

theorem amplitude_components {v : M → AmplitudeSpace} (hv : Smooth v) :
    SmoothAmplitudes I (fun m => amplitudes (v m)) :=
  ⟨(ContinuousLinearMap.proj 0).contMDiff.comp hv,(ContinuousLinearMap.proj 1).contMDiff.comp hv,
    (ContinuousLinearMap.proj 2).contMDiff.comp hv,(ContinuousLinearMap.proj 3).contMDiff.comp hv⟩

private theorem projected {n v : M → V} (hn : Smooth n) (hv : Smooth v) :
    Smooth (fun m => tangentProjection (n m) (v m)) := hv.sub ((smooth_dot hn hv).smul hn)

variable {t : ℝ} (ht : 0<t) {α : M → Amplitudes} (hα : SmoothAmplitudes I α)
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    {P : M → Petersen.Total} (hP : ContMDiff I totalModel ∞ P)

include hα hf hP

private theorem varying_prescribed {v w : M → T} (hv : Smooth v) (hw : Smooth w) :
    Smooth (fun m => prescribedTensor ht (α m) f 1 (P m) (v m) (w m)) := by
  let hp := Cheeger.ambientPoint_smooth.comp hP
  simp only [prescribedTensor_apply,one_pow,one_mul]
  exact (((smooth_metric ht hp hv hw).add (smooth_first_amplitudes ht hα hp hv hw)).add
    (smooth_second_amplitudes ht hα hp hv hw (hf.faa.comp hP) (hf.fbb.comp hP) (hf.fab.comp hP)
      (hf.ad.comp hP) (hf.bd.comp hP))).add (smooth_third ht hp hv hw (hf.chi.comp hP))

private theorem varying_vertical {v w : M → V} (hv : Smooth v) (hw : Smooth w) :
    Smooth (fun m => Schur.pair (vertMatrix ht (α m) f 1 (P m)) (v m) (w m)) := by
  simp only [vertMatrix_pair]
  have hn := Cheeger.point_smooth.comp (contMDiff_snd.comp hP)
  exact (varying_prescribed ht hα hf hP (contMDiff_const.prodMk_space (projected hn hv))
    (contMDiff_const.prodMk_space (projected hn hw))).add ((smooth_dot hn hv).mul (smooth_dot hn hw))

/-- Smoothness in amplitude and position at all regular vertical blocks. -/
theorem fullForm_amplitudes (x : M) (hd : (vertMatrix ht (α x) f 1 (P x)).det ≠ 0) :
    ContMDiffAt I 𝓘(ℝ,T →L[ℝ] T →L[ℝ] ℝ) ∞ (fun m => fullForm ht (α m) f 1 (P m)) x := by
  apply schurForm_smoothAt (A := fun m => baseMatrix t (α m).c 1 (P m).1)
    (B := fun m => mixedMatrix ht (α m) f 1 (P m)) (C := fun m => vertMatrix ht (α m) f 1 (P m)) _ _ _ x hd
  · intro i j
    simp only [baseMatrix,LinearMap.BilinForm.toMatrix'_apply,baseTensor_apply]
    exact smooth_base_amplitudes t hα.c contMDiff_const
      (Cheeger.point_smooth.comp (contMDiff_fst.comp hP)) contMDiff_const contMDiff_const
  · intro i j
    simp_rw [←pair_single (mixedMatrix ht _ _ _ _) i j,mixedMatrix_pair]
    exact varying_prescribed ht hα hf hP contMDiff_const
      (contMDiff_const.prodMk_space (projected (Cheeger.point_smooth.comp (contMDiff_snd.comp hP)) contMDiff_const))
  · intro i j
    simp_rw [←pair_single (vertMatrix ht _ _ _ _) i j]
    exact varying_vertical ht hα hf hP contMDiff_const contMDiff_const
end

variable {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (hχ : ∀ p, (f p).chi=0)

include hχ in
theorem vert_zero_amplitudes (p : Petersen.Total) :
    vertMatrix ht (amplitudes 0) f 1 p = vertMatrix ht (amplitudes 0) f 0 p := by
  ext i j
  simp_rw [←pair_single _ i j,vertMatrix_pair,prescribedTensor_apply]
  simp [first,second,third,hχ,amplitudes]

include hf hχ in
/-- Vertical positivity holds on a ball of four-dimensional amplitudes
independent of the point on the sphere product. -/
theorem eventually_amplitudes_positive : ∀ᶠ v in 𝓝 (0:AmplitudeSpace), FamilyPositive ht (amplitudes v) f 1 := by
  let K := (univ : Set Petersen.Total) ×ˢ Metric.sphere (0:V) 1
  let eval (z : AmplitudeSpace × (Petersen.Total × V)) :=
    Schur.pair (vertMatrix ht (amplitudes z.1) f 1 z.2.1) z.2.2 z.2.2
  have hc : Continuous eval := by
    let I := 𝓘(ℝ,AmplitudeSpace).prod (totalModel.prod 𝓘(ℝ,V))
    have h : SmoothFn I eval := varying_vertical ht (amplitude_components contMDiff_fst) hf
      (contMDiff_fst.comp contMDiff_snd) (contMDiff_snd.comp contMDiff_snd) (contMDiff_snd.comp contMDiff_snd)
    exact h.continuous
  have hK : IsCompact K := isCompact_univ.prod (isCompact_sphere _ _)
  have hp : ∀ᶠ v in 𝓝 (0:AmplitudeSpace), ∀ y ∈ K, 0 < eval (v,y) := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    apply (isOpen_lt continuous_const hc).mem_nhds
    change 0 < Schur.pair (vertMatrix ht (amplitudes 0) f 1 y.1) _ _
    rw [vert_zero_amplitudes ht hχ]
    exact vert_zero_positive ht _ _ _ fun he => by
      change y.2 = 0 at he
      have h := hy.2
      simp [he] at h
  filter_upwards [hp] with v hv p k hk
  have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have h := hv (p,‖k‖⁻¹ • k) ⟨mem_univ _,by simp [norm_smul,inv_mul_cancel₀ hn.ne']⟩
  change 0 < (‖k‖⁻¹ • k) ⬝ᵥ _ *ᵥ (‖k‖⁻¹ • k) at h
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (inv_nonneg.mpr hn.le)) (inv_nonneg.mpr hn.le)

end Petersen.MetricFamily
