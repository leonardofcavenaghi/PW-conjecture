import Petersen.HorizontalAxis
import Petersen.DiagonalAxisRegularity

/-! # Joint regularity in the variable horizontal rotation axis -/

noncomputable section
namespace Petersen.HorizontalAxis
open Background Perturbation MetricFamily Matrix Manifold
open scoped Matrix ContDiff
local notation "T" => Background.Total
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
local notation "Smooth" => SmoothFn I

theorem prescribed_smooth {t : ℝ} (ht : 0<t) {P X Y : M → T} {w : M → Vec} {c q : M → ℝ}
    (hp : Smooth P) (hx : Smooth X) (hy : Smooth Y) (hw : Smooth w) (hc : Smooth c) (hq : Smooth q) :
    Smooth (fun m => prescribed (P m) ht (c m) (w m) (q m) (X m) (Y m)) := by
  let W (m : M) := rotation (P m) (w m)
  let Z (m : M) := rotation (P m) ez
  let U (m : M) := V (P m) ez
  have hW : Smooth W := (Cheeger.rotationL.contMDiff.comp hp).clm_apply hw
  have hZ : Smooth Z := (Cheeger.rotationL.contMDiff.comp hp).clm_apply contMDiff_const
  have hU : Smooth U := contMDiff_const.prodMk_space
    (smooth_cross contMDiff_const ((ContinuousLinearMap.snd ℝ Vec Vec).contMDiff.comp hp))
  have hpair {A B : M → T} (ha : Smooth A) (hb : Smooth B) :
      Smooth (fun m => sym (flat (P m) ht (A m)) (flat (P m) ht (B m)) (X m) (Y m)) := by
    simp only [sym_apply]
    exact (((smooth_metric ht hp ha hx).mul (smooth_metric ht hp hb hy)).add
      ((smooth_metric ht hp hb hx).mul (smooth_metric ht hp ha hy))).div_const 2
  simp only [prescribed,first,second,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.toLinearMap₁₂_apply,Cheeger.ambientForm_apply ht]
  exact ((smooth_metric ht hp hx hy).add (hq.mul ((hc.mul (hpair hZ hZ)).add (hpair hW hU)))).add
    ((hq.pow 2).mul (((((hc.pow 2).mul (smooth_metric ht hp hZ hZ)).mul (hpair hZ hZ)).add
      (((smooth_metric ht hp hW hW).div_const 4).mul (hpair hU hU))).add
      ((hc.mul (smooth_metric ht hp hZ hW)).mul (hpair hZ hU))))

theorem vertical_smooth {t : ℝ} (ht : 0<t) {P : M → T} {w : M → Vec} {c q : M → ℝ}
    (hp : Smooth P) (hw : Smooth w) (hc : Smooth c) (hq : Smooth q) (i j : Fin 3) :
    Smooth (fun m => DiagonalAxes.vertical (P m).2 (prescribed (P m) ht (c m) (w m) (q m)) i j) := by
  have hn := (ContinuousLinearMap.snd ℝ Vec Vec).contMDiff.comp hp
  simp_rw [←pair_single (DiagonalAxes.vertical _ _) i j,DiagonalAxes.vertical_pair]
  exact (prescribed_smooth ht hp (contMDiff_const.prodMk_space (Antipodal.projection_smooth hn contMDiff_const))
    (contMDiff_const.prodMk_space (Antipodal.projection_smooth hn contMDiff_const)) hw hc hq).add
    ((smooth_dot hn contMDiff_const).mul (smooth_dot hn contMDiff_const))

theorem form_smoothAt {t : ℝ} (ht : 0<t) {P : M → T} {w : M → Vec} {c q : M → ℝ}
    (hp : Smooth P) (hw : Smooth w) (hc : Smooth c) (hq : Smooth q) (x : M)
    (hd : (DiagonalAxes.vertical (P x).2 (prescribed (P x) ht (c x) (w x) (q x))).det ≠ 0) :
    ContMDiffAt I 𝓘(ℝ,T →L[ℝ] T →L[ℝ] ℝ) ∞ (fun m => form (P m) ht (c m) (w m) (q m)) x := by
  let F (m : M) := prescribed (P m) ht (c m) (w m) (q m)
  have hn := (ContinuousLinearMap.snd ℝ Vec Vec).contMDiff.comp hp
  apply schurForm_smoothAt (A:=fun m => (baseTensor t (c m) (q m) (P m).1).toMatrix')
    (B:=fun m => DiagonalAxes.mixed (P m).2 (F m)) (C:=fun m => DiagonalAxes.vertical (P m).2 (F m)) _ _ _ x hd
  · intro i j
    simp only [LinearMap.BilinForm.toMatrix'_apply,baseTensor_apply]
    exact smooth_base_amplitudes _ hc hq ((ContinuousLinearMap.fst ℝ Vec Vec).contMDiff.comp hp) contMDiff_const contMDiff_const
  · intro i j
    simp_rw [←pair_single (DiagonalAxes.mixed _ _) i j,DiagonalAxes.mixed_pair]
    exact prescribed_smooth ht hp contMDiff_const (contMDiff_const.prodMk_space
      (Antipodal.projection_smooth hn contMDiff_const)) hw hc hq
  · exact vertical_smooth ht hp hw hc hq
end

/-- Vertical invertibility at zero amplitude is inherited from the actual Cheeger metric. -/
theorem vertical_at_zero {t : ℝ} (ht : 0<t) (p : Petersen.Total) :
    IsUnit (DiagonalAxes.vertical (Cheeger.point p.2) (prescribed (Cheeger.ambientPoint p) ht 0 0 1)).det := by
  let f := Certificate.BackgroundJets.uncorrected
  have he := prescribed_ex p ht 0 0 1 f (by rfl)
  simp only [zero_smul] at he
  rw [he]
  change IsUnit (vertMatrix ht (amplitudes 0) f 1 p).det
  rw [vert_zero_amplitudes ht (fun _ => rfl)]
  exact (vert_zero_positive ht (amplitudes 0) (f:=f) p).isUnit_det

end Petersen.HorizontalAxis
