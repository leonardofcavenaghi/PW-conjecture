import Petersen.SmoothBackground
import Petersen.MetricFamily

/-! # Smoothness of the prescribed tensor fields

All six scalar corrections are functions on the sphere product. The
coefficientwise hypotheses below are the smoothness used for Schur assembly.
-/

noncomputable section
namespace Petersen.MetricFamily
open Background Perturbation ContinuousLinearMap
open scoped Matrix ContDiff Manifold

structure SmoothCorrections (f : Petersen.Total → CorrectionValues) : Prop where
  faa : ContMDiff totalModel 𝓘(ℝ) ∞ fun p => (f p).faa
  fbb : ContMDiff totalModel 𝓘(ℝ) ∞ fun p => (f p).fbb
  fab : ContMDiff totalModel 𝓘(ℝ) ∞ fun p => (f p).fab
  ad : ContMDiff totalModel 𝓘(ℝ) ∞ fun p => (f p).ad
  bd : ContMDiff totalModel 𝓘(ℝ) ∞ fun p => (f p).bd
  chi : ContMDiff totalModel 𝓘(ℝ) ∞ fun p => (f p).chi

local notation "T" => Background.Total
local notation "V₃" => Background.Vec

section Smoothness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

abbrev SmoothFn (I : ModelWithCorners ℝ E H) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : M → F) := ContMDiff I 𝓘(ℝ,F) ∞ f

local notation "Smooth" => SmoothFn I
set_option maxHeartbeats 1000000

/-- Joint smoothness of the Cheeger metric as positive time and the ambient vectors vary. -/
theorem smooth_metric_time {P X Y : M → T} {t : M → ℝ} (ht : ∀ m, 0 < t m) (hτ : Smooth t)
    (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) :
    Smooth (fun m => metric (P m) (ht m) (X m) (Y m)) := by
  let G (m : M) := (cometricEquiv (P m) (ht m)).toContinuousLinearEquiv
  have he : (fun m => (G m).toContinuousLinearMap) = fun m =>
      ContinuousLinearMap.id ℝ T + t m • (Cheeger.rotationL (P m)).comp (Cheeger.momentumL (P m)) := by
    funext m
    ext v i <;> rfl
  have hs : Smooth (fun m => (G m).toContinuousLinearMap) := by
    rw [he]
    exact contMDiff_const.add (hτ.smul ((Cheeger.rotationL.contMDiff.comp hP).clm_comp
      (Cheeger.momentumL.contMDiff.comp hP)))
  have hi : Smooth (fun m => (G m).toContinuousLinearMap.inverse) :=
    fun m => (contDiffAt_map_inverse (n:=∞) (G m)).contMDiffAt.comp m (hs m)
  have hx := hi.clm_apply hX
  simp only [ContinuousLinearMap.inverse_equiv] at hx
  simp only [metric,div_eq_inv_mul]
  exact ((ContinuousLinearMap.mul ℝ ℝ).contMDiff.comp (contMDiff_const (c:=(2:ℝ)⁻¹))).clm_apply
    (((contMDiff_const (c:=Cheeger.roundB)).clm_apply hx).clm_apply hY)

theorem smooth_metric {P X Y : M → T} {t : ℝ} (ht : 0 < t)
    (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) :
    Smooth (fun m => metric (P m) ht (X m) (Y m)) := by
  simp_rw [← Cheeger.ambientForm_apply ht]
  exact (((Cheeger.ambientForm_smooth ht).comp hP).clm_apply hX).clm_apply hY

theorem smooth_dot {v w : M → V₃} (hv : Smooth v) (hw : Smooth w) :
    Smooth (fun m => v m ⬝ᵥ w m) :=
  ((contMDiff_const (c := Cheeger.dotB)).clm_apply hv).clm_apply hw

theorem smooth_cross {v w : M → V₃} (hv : Smooth v) (hw : Smooth w) :
    Smooth (fun m => v m ⨯₃ w m) :=
  (crossProduct.toContinuousBilinearMap.contMDiff.comp hv).clm_apply hw

private theorem smooth_rotation {P : M → T} {w : M → V₃} (hP : Smooth P) (hw : Smooth w) :
    Smooth (fun m => rotation (P m) (w m)) :=
  (Cheeger.rotationL.contMDiff.comp hP).clm_apply hw

private theorem smooth_fst {P : M → T} (hp : Smooth P) : Smooth (fun m => (P m).1) :=
  (ContinuousLinearMap.fst ℝ V₃ V₃).contMDiff.comp hp

private theorem smooth_snd {P : M → T} (hp : Smooth P) : Smooth (fun m => (P m).2) :=
  (ContinuousLinearMap.snd ℝ V₃ V₃).contMDiff.comp hp

private theorem smooth_J {P : M → T} {w : M → V₃} (hP : Smooth P) (hw : Smooth w) :
    Smooth (fun m => J (P m) (w m)) :=
  (smooth_cross hw (smooth_fst hP)).prodMk_space (smooth_cross hw (smooth_snd hP)).neg

private theorem smooth_V {P : M → T} {w : M → V₃} (hP : Smooth P) (hw : Smooth w) :
    Smooth (fun m => V (P m) (w m)) :=
  contMDiff_const.prodMk_space (smooth_cross hw (smooth_snd hP))

private theorem smooth_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : M → F} (hf : Smooth f) (hg : Smooth g) : Smooth (fun m => f m + g m) := hf.add hg

private theorem smooth_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : M → F} (hf : Smooth f) (hg : Smooth g) : Smooth (fun m => f m - g m) := hf.sub hg

private theorem smooth_mul {f g : M → ℝ} (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun m => f m * g m) := ((ContinuousLinearMap.mul ℝ ℝ).contMDiff.comp hf).clm_apply hg

/-- Differentiate a tensor expression built from Euclidean operations. -/
local macro "tensor_smooth" : tactic => `(tactic|
  repeat' first
    | assumption | exact contMDiff_const
    | with_reducible apply smooth_metric_time | with_reducible apply smooth_metric | with_reducible apply smooth_rotation
    | with_reducible apply smooth_J | with_reducible apply smooth_V
    | with_reducible apply smooth_dot | with_reducible apply smooth_cross
    | with_reducible apply smooth_fst | with_reducible apply smooth_snd
    | with_reducible apply smooth_add | with_reducible apply smooth_sub | with_reducible apply smooth_mul)

/-- The amplitudes as well as the evaluation point may vary. -/
structure SmoothAmplitudes (I : ModelWithCorners ℝ E H) (a : M → Amplitudes) : Prop where
  A : SmoothFn I (fun x => (a x).A)
  B : SmoothFn I (fun x => (a x).B)
  c : SmoothFn I (fun x => (a x).c)
  d : SmoothFn I (fun x => (a x).d)

theorem smooth_first_time {P X Y : M → T} {t : M → ℝ} (ht : ∀ m, 0 < t m) (hτ : Smooth t) {a : M → Amplitudes}
    (ha : SmoothAmplitudes I a) (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) :
    Smooth (fun m => first (P m) (ht m) (a m) (X m) (Y m)) := by
  obtain ⟨hA,hB,hc,hd⟩ := ha
  simp only [first,tensorA,tensorB,sym_apply,flat,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,nsmul_eq_mul,div_eq_mul_inv]
  tensor_smooth

theorem smooth_first_amplitudes {P X Y : M → T} {t : ℝ} (ht : 0 < t) {a : M → Amplitudes}
    (ha : SmoothAmplitudes I a) (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) :
    Smooth (fun m => first (P m) ht (a m) (X m) (Y m)) :=
  smooth_first_time (fun _ => ht) contMDiff_const ha hP hX hY

theorem smooth_second_time {P X Y : M → T} {t : M → ℝ} (ht : ∀ m, 0 < t m) (hτ : Smooth t) {a : M → Amplitudes}
    (ha : SmoothAmplitudes I a) {f : M → CorrectionValues} (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y)
    (hfaa : Smooth fun m => (f m).faa) (hfbb : Smooth fun m => (f m).fbb)
    (hfab : Smooth fun m => (f m).fab) (had : Smooth fun m => (f m).ad)
    (hbd : Smooth fun m => (f m).bd) :
    Smooth (fun m => second (P m) (ht m) (a m) (f m) (X m) (Y m)) := by
  obtain ⟨hA,hB,hc,hd⟩ := ha
  simp only [second,sym_apply,flat,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,sq]
  tensor_smooth

theorem smooth_second_amplitudes {P X Y : M → T} {t : ℝ} (ht : 0 < t) {a : M → Amplitudes}
    (ha : SmoothAmplitudes I a) {f : M → CorrectionValues} (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y)
    (hfaa : Smooth fun m => (f m).faa) (hfbb : Smooth fun m => (f m).fbb)
    (hfab : Smooth fun m => (f m).fab) (had : Smooth fun m => (f m).ad)
    (hbd : Smooth fun m => (f m).bd) :
    Smooth (fun m => second (P m) ht (a m) (f m) (X m) (Y m)) :=
  smooth_second_time (fun _ => ht) contMDiff_const ha hP hX hY hfaa hfbb hfab had hbd

theorem smooth_base_time {P X Y : M → V₃} {c S : M → ℝ} {t : M → ℝ} (ht : ∀ m, 0 < t m) (hτ : Smooth t)
    (hc : Smooth c) (hs : Smooth S) (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) :
    Smooth (fun m => base (P m) (t m) (c m) (S m) (X m) (Y m)) := by
  unfold base baseRound
  simp only [div_eq_mul_inv,sq]
  have hinv : Smooth (fun m => (2*(1+t m))⁻¹) :=
    (smooth_mul contMDiff_const (smooth_add contMDiff_const hτ)).inv₀ (fun m => by have := ht m; positivity)
  tensor_smooth

theorem smooth_base_amplitudes {P X Y : M → V₃} {c S : M → ℝ} (t : ℝ)
    (hc : Smooth c) (hs : Smooth S) (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) :
    Smooth (fun m => base (P m) t (c m) (S m) (X m) (Y m)) := by
  unfold base baseRound
  simp only [div_eq_mul_inv,sq]
  tensor_smooth

theorem smooth_first {P X Y : M → T} {t : ℝ} (ht : 0 < t) (a : Amplitudes)
    (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) :
    Smooth (fun m => first (P m) ht a (X m) (Y m)) := by
  simp only [first, tensorA, tensorB, sym_apply, flat, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [nsmul_eq_mul, div_eq_mul_inv]
  tensor_smooth

theorem smooth_second {P X Y : M → T} {t : ℝ} (ht : 0 < t) (a : Amplitudes)
    {f : M → CorrectionValues} (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y)
    (hfaa : Smooth fun m => (f m).faa) (hfbb : Smooth fun m => (f m).fbb)
    (hfab : Smooth fun m => (f m).fab) (had : Smooth fun m => (f m).ad)
    (hbd : Smooth fun m => (f m).bd) :
    Smooth (fun m => second (P m) ht a (f m) (X m) (Y m)) := by
  simp only [second, sym_apply, flat, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  simp only [div_eq_mul_inv]
  tensor_smooth

theorem smooth_third_time {P X Y : M → T} {t : M → ℝ} (ht : ∀ m, 0 < t m) (hτ : Smooth t) {f : M → CorrectionValues}
    (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) (hchi : Smooth fun m => (f m).chi) :
    Smooth (fun m => third (P m) (ht m) (f m) (X m) (Y m)) := by
  simp only [third, sym_apply, flat, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
  simp only [div_eq_mul_inv]
  tensor_smooth

theorem smooth_third {P X Y : M → T} {t : ℝ} (ht : 0 < t) {f : M → CorrectionValues}
    (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) (hchi : Smooth fun m => (f m).chi) :
    Smooth (fun m => third (P m) ht (f m) (X m) (Y m)) :=
  smooth_third_time (fun _ => ht) contMDiff_const hP hX hY hchi

theorem smooth_base {P X Y : M → V₃} (t c s : ℝ) (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) :
    Smooth (fun m => base (P m) t c s (X m) (Y m)) := by
  unfold base baseRound
  simp only [div_eq_mul_inv]
  tensor_smooth

theorem smooth_base_param {P X Y : M → V₃} {S : M → ℝ} (t c : ℝ)
    (hs : Smooth S) (hP : Smooth P) (hX : Smooth X) (hY : Smooth Y) :
    Smooth (fun m => base (P m) t c (S m) (X m) (Y m)) := by
  unfold base baseRound
  simp only [div_eq_mul_inv, sq]
  tensor_smooth

end Smoothness
end Petersen.MetricFamily
