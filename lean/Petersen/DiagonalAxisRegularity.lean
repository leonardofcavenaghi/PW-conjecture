import Petersen.DiagonalAxisCovariance
import Petersen.NormalizedABRegularity

/-! # Smoothness and positivity for the six-parameter diagonal-axis test -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal Manifold Filter Topology Set
open scoped Matrix ContDiff
local notation "T" => Background.Total
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M H : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
local notation "Smooth" => SmoothFn I

theorem prescribed_smooth {P X Y : M → T} {W : M → Axes} {S : M → ℝ} {t : ℝ} (ht : 0<t)
    (hp : Smooth P) (hw : Smooth W) (hs : Smooth S) (hx : Smooth X) (hy : Smooth Y) :
    Smooth (fun m=>prescribed (P m) ht (W m) (S m) (X m) (Y m)) := by
  simp only [prescribed_apply]
  simpa only [one_mul] using independent_axes_smooth ht 1 1 hp hs
    ((ContinuousLinearMap.fst ℝ Vec Vec).contMDiff.comp hw) ((ContinuousLinearMap.snd ℝ Vec Vec).contMDiff.comp hw) hx hy

theorem mixed_smooth {P : M → T} {W : M → Axes} {S : M → ℝ} {t : ℝ} (ht : 0<t)
    (hp : Smooth P) (hw : Smooth W) (hs : Smooth S) (i j : Fin 3) :
    Smooth (fun m=>mixed (P m).2 (prescribed (P m) ht (W m) (S m)) i j) := by
  simp_rw [←pair_single (mixed _ _) i j,mixed_pair]
  exact prescribed_smooth ht hp hw hs contMDiff_const (contMDiff_const.prodMk_space
    (projection_smooth ((ContinuousLinearMap.snd ℝ Vec Vec).contMDiff.comp hp) contMDiff_const))

theorem vertical_eval_smooth {P : M → T} {W : M → Axes} {S : M → ℝ} {u v : M → Vec} {t : ℝ} (ht : 0<t)
    (hp : Smooth P) (hw : Smooth W) (hs : Smooth S) (hu : Smooth u) (hv : Smooth v) :
    Smooth (fun m=>Schur.pair (vertical (P m).2 (prescribed (P m) ht (W m) (S m))) (u m) (v m)) := by
  have hn := (ContinuousLinearMap.snd ℝ Vec Vec).contMDiff.comp hp
  simp only [vertical_pair]
  exact (prescribed_smooth ht hp hw hs (contMDiff_const.prodMk_space (projection_smooth hn hu))
    (contMDiff_const.prodMk_space (projection_smooth hn hv))).add ((smooth_dot hn hu).mul (smooth_dot hn hv))

theorem vertical_smooth {P : M → T} {W : M → Axes} {S : M → ℝ} {t : ℝ} (ht : 0<t)
    (hp : Smooth P) (hw : Smooth W) (hs : Smooth S) (i j : Fin 3) :
    Smooth (fun m=>vertical (P m).2 (prescribed (P m) ht (W m) (S m)) i j) := by
  simp_rw [←pair_single (vertical _ _) i j]
  exact vertical_eval_smooth ht hp hw hs contMDiff_const contMDiff_const

theorem form_smoothAt {P : M → T} {W : M → Axes} {S : M → ℝ} {t : ℝ} (ht : 0<t)
    (hp : Smooth P) (hw : Smooth W) (hs : Smooth S) (x : M)
    (hd : (vertical (P x).2 (prescribed (P x) ht (W x) (S x))).det≠0) :
    ContMDiffAt I 𝓘(ℝ,T →L[ℝ] T →L[ℝ] ℝ) ∞ (fun m=>form (P m) ht (W m) (S m)) x :=
  schurForm_smoothAt (A:=fun _=>abBase t) (B:=fun m=>mixed (P m).2 (prescribed (P m) ht (W m) (S m)))
    (C:=fun m=>vertical (P m).2 (prescribed (P m) ht (W m) (S m))) (fun _ _=>contMDiff_const)
    (mixed_smooth ht hp hw hs) (vertical_smooth ht hp hw hs) x hd
end

theorem vertical_zero_positive {t : ℝ} (ht : 0<t) (p : Petersen.Total) (W : Axes) :
    Schur.StrictlyPositive (vertical (Cheeger.ambientPoint p).2 (prescribed (Cheeger.ambientPoint p) ht W 0)) := by
  let a : Amplitudes := ⟨0,0,0,0⟩
  let f (_ : Petersen.Total) : CorrectionValues := ⟨0,0,0,0,0,0⟩
  have hF : prescribed (Cheeger.ambientPoint p) ht W 0=prescribedTensor ht a f 0 p := by
    apply LinearMap.ext; intro X; apply LinearMap.ext; intro Y
    simp [prescribed_apply,prescribedTensor_apply]
  rw [hF]
  exact vert_zero_positive ht a (f:=f) p

/-- Uniform positivity persists in any smooth parameter model over the entire
sphere product. -/
theorem positive_near_parameter {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {t : ℝ} (ht : 0<t) {W : A → Axes} {S : A → ℝ} (hw : ContDiff ℝ ∞ W) (hs : ContDiff ℝ ∞ S)
    (a : A) (h₀ : ∀ p : Petersen.Total,Schur.StrictlyPositive
      (vertical (Cheeger.ambientPoint p).2 (prescribed (Cheeger.ambientPoint p) ht (W a) (S a)))) :
    ∀ᶠ q in 𝓝 a,∀ p : Petersen.Total,
      Schur.StrictlyPositive (vertical (Cheeger.ambientPoint p).2 (prescribed (Cheeger.ambientPoint p) ht (W q) (S q))) := by
  let K := (univ : Set Petersen.Total) ×ˢ Metric.sphere (0:Vec) 1
  let eval (z : A × (Petersen.Total × Vec)) := Schur.pair
    (vertical (Cheeger.ambientPoint z.2.1).2 (prescribed (Cheeger.ambientPoint z.2.1) ht (W z.1) (S z.1))) z.2.2 z.2.2
  have hc : Continuous eval := by
    let I := 𝓘(ℝ,A).prod (totalModel.prod 𝓘(ℝ,Vec))
    have hh : SmoothFn I eval :=
      vertical_eval_smooth ht (Cheeger.ambientPoint_smooth.comp (contMDiff_fst.comp contMDiff_snd))
        (hw.contMDiff.comp contMDiff_fst) (hs.contMDiff.comp contMDiff_fst) (contMDiff_snd.comp contMDiff_snd) (contMDiff_snd.comp contMDiff_snd)
    exact hh.continuous
  have hK : IsCompact K := isCompact_univ.prod (isCompact_sphere _ _)
  have hpos : ∀ᶠ q in 𝓝 a,∀ y ∈ K,0 < eval (q,y) := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    apply (isOpen_lt continuous_const hc).mem_nhds
    exact h₀ y.1 _ fun he=>by
      change y.2=0 at he
      have h := hy.2
      simp [he] at h
  filter_upwards [hpos] with q hq p v hv
  have hn : 0<‖v‖ := norm_pos_iff.mpr hv
  have h:= hq (p,‖v‖⁻¹ • v) ⟨mem_univ _,by simp [norm_smul,inv_mul_cancel₀ hn.ne']⟩
  change 0 < (‖v‖⁻¹ • v) ⬝ᵥ _ *ᵥ (‖v‖⁻¹ • v) at h
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (inv_nonneg.mpr hn.le)) (inv_nonneg.mpr hn.le)

theorem eventually_positive {t : ℝ} (ht : 0<t) (W : Axes) :
    ∀ᶠ q in 𝓝 (0:ℝ),∀ p : Petersen.Total,
      Schur.StrictlyPositive (vertical (Cheeger.ambientPoint p).2 (prescribed (Cheeger.ambientPoint p) ht W q)) :=
  positive_near_parameter ht contDiff_const contDiff_id 0 (fun p=>vertical_zero_positive ht p W)

theorem prescribed_scale (p : T) {t : ℝ} (ht : 0<t) (q : ℝ) (W : Axes) :
    prescribed p ht (q • W) 1=prescribed p ht W q := by
  apply LinearMap.ext; intro X; apply LinearMap.ext; intro Y
  simp only [prescribed_apply,Prod.smul_fst,Prod.smul_snd,(axes_smul p X Y ht W.1 q).1,(axes_smul p X Y ht W.2 q).2,one_mul,mul_add]

theorem eventually_axes_positive {t : ℝ} (ht : 0<t) :
    ∀ᶠ W in 𝓝 (0:Axes),∀ p : Petersen.Total,
      Schur.StrictlyPositive (vertical (Cheeger.ambientPoint p).2 (prescribed (Cheeger.ambientPoint p) ht W 1)) := by
  apply positive_near_parameter ht contDiff_id contDiff_const (0:Axes)
  intro p
  have he := prescribed_scale (Cheeger.ambientPoint p) ht 0 (0:Axes)
  simp only [zero_smul] at he
  change Schur.StrictlyPositive (vertical (Cheeger.ambientPoint p).2 (prescribed (Cheeger.ambientPoint p) ht 0 1))
  rw [he]
  exact vertical_zero_positive ht p 0

end Petersen.DiagonalAxes
