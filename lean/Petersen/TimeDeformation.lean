import Petersen.AmplitudeRegularity

/-! # Joint regularity of the actual Schur family in positive Cheeger time -/

noncomputable section
namespace Petersen.MetricFamily
open Perturbation Background Matrix Filter Topology Manifold Set
open scoped ContDiff Matrix
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100
local notation "T" => Background.Total
local notation "V" => Background.Vec

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- Smoothness of the six scalar inputs along a given parameter and position map. -/
structure SmoothCorrectionValues (I : ModelWithCorners ℝ E H) (u : M → CorrectionValues) : Prop where
  faa : SmoothFn I (fun x => (u x).faa)
  fbb : SmoothFn I (fun x => (u x).fbb)
  fab : SmoothFn I (fun x => (u x).fab)
  ad : SmoothFn I (fun x => (u x).ad)
  bd : SmoothFn I (fun x => (u x).bd)
  chi : SmoothFn I (fun x => (u x).chi)

theorem SmoothCorrections.along {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    {P : M → Petersen.Total} (hP : ContMDiff I totalModel ∞ P) :
    SmoothCorrectionValues I (f ∘ P) :=
  ⟨hf.faa.comp hP,hf.fbb.comp hP,hf.fab.comp hP,hf.ad.comp hP,hf.bd.comp hP,hf.chi.comp hP⟩

section
variable {t q : M → ℝ} (ht : ∀ m, 0<t m) (hτ : SmoothFn I t) (hq : SmoothFn I q)
  {α : M → Amplitudes} (hα : SmoothAmplitudes I α)
  {P : M → Petersen.Total} (hP : ContMDiff I totalModel ∞ P)
  {F : M → Petersen.Total → CorrectionValues}
  (hF : SmoothCorrectionValues I (fun m => F m (P m)))

include hτ hq hα hP hF

theorem prescribed_varying {X Y : M → T} (hx : SmoothFn I X) (hy : SmoothFn I Y) :
    SmoothFn I (fun m => prescribedTensor (ht m) (α m) (F m) (q m) (P m) (X m) (Y m)) := by
  let p := Cheeger.ambientPoint ∘ P
  have hp : SmoothFn I p := Cheeger.ambientPoint_smooth.comp hP
  have h₀ := smooth_metric_time (I:=I) ht hτ hp hx hy
  have h₁ := smooth_first_time (I:=I) ht hτ hα hp hx hy
  have h₂ := smooth_second_time (I:=I) (f:=fun m => F m (P m)) ht hτ hα hp hx hy hF.faa hF.fbb
    hF.fab hF.ad hF.bd
  have h₃ := smooth_third_time (I:=I) (f:=fun m => F m (P m)) ht hτ hp hx hy hF.chi
  have mul {u v : M → ℝ} (hu : SmoothFn I u) (hv : SmoothFn I v) : SmoothFn I (fun m => u m * v m) :=
    ((ContinuousLinearMap.mul ℝ ℝ).contMDiff.comp hu).clm_apply hv
  have q₂ : SmoothFn I (fun m => q m ^ 2) := by simpa only [sq] using mul hq hq
  have q₃ : SmoothFn I (fun m => q m ^ 3) := by simpa only [pow_succ (q _) 2] using mul q₂ hq
  have h : SmoothFn I (fun m => metric (p m) (ht m) (X m) (Y m) + q m*first (p m) (ht m) (α m) (X m) (Y m) +
      q m^2*second (p m) (ht m) (α m) (F m (P m)) (X m) (Y m) + q m^3*third (p m) (ht m) (F m (P m)) (X m) (Y m)) :=
    ((h₀.add (mul hq h₁)).add (mul q₂ h₂)).add (mul q₃ h₃)
  exact h.congr (fun m => (prescribedTensor_apply _ _ _ _ _ _ _))

theorem vertical_varying (i j : Fin 3) :
    SmoothFn I (fun m => vertMatrix (ht m) (α m) (F m) (q m) (P m) i j) := by
  have hn := Cheeger.point_smooth.comp (contMDiff_snd.comp hP)
  have hproj (k : Fin 3) : SmoothFn I (fun m => tangentProjection (Cheeger.point (P m).2) (Pi.single k 1)) :=
    contMDiff_const.sub ((smooth_dot hn contMDiff_const).smul hn)
  simp_rw [←pair_single (vertMatrix _ _ _ _ _) i j,vertMatrix_pair]
  exact (prescribed_varying (I:=I) ht hτ hq hα hP hF (contMDiff_const.prodMk_space (hproj i))
    (contMDiff_const.prodMk_space (hproj j))).add
    ((smooth_dot hn contMDiff_const).mul (smooth_dot hn contMDiff_const))

/-- All four amplitudes, Cheeger time, deformation scale and both sphere points
may vary together. At every regular vertical block the full assembled bilinear
form varies smoothly. -/
theorem fullForm_varying (x : M) (hd : (vertMatrix (ht x) (α x) (F x) (q x) (P x)).det ≠ 0) :
    ContMDiffAt I 𝓘(ℝ,T →L[ℝ] T →L[ℝ] ℝ) ∞
      (fun m => fullForm (ht m) (α m) (F m) (q m) (P m)) x := by
  apply schurForm_smoothAt (A:=fun m => baseMatrix (t m) (α m).c (q m) (P m).1)
    (B:=fun m => mixedMatrix (ht m) (α m) (F m) (q m) (P m))
    (C:=fun m => vertMatrix (ht m) (α m) (F m) (q m) (P m)) _ _ _ x hd
  · intro i j
    simp only [baseMatrix,LinearMap.BilinForm.toMatrix'_apply,baseTensor_apply]
    exact smooth_base_time (I:=I) ht hτ hα.c hq (Cheeger.point_smooth.comp (contMDiff_fst.comp hP))
      contMDiff_const contMDiff_const
  · intro i j
    have hn := Cheeger.point_smooth.comp (contMDiff_snd.comp hP)
    simp_rw [←pair_single (mixedMatrix _ _ _ _ _) i j,mixedMatrix_pair]
    exact prescribed_varying (I:=I) ht hτ hq hα hP hF contMDiff_const (contMDiff_const.prodMk_space
      (contMDiff_const.sub ((smooth_dot hn contMDiff_const).smul hn)))
  · exact vertical_varying (I:=I) ht hτ hq hα hP hF

end

variable {t q : M → ℝ} (ht : ∀ m, 0<t m) (hτ : SmoothFn I t) (hq : SmoothFn I q)
  {α : M → Amplitudes} (hα : SmoothAmplitudes I α)
  {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
  {P : M → Petersen.Total} (hP : ContMDiff I totalModel ∞ P)

include hτ hq hα hf hP

theorem prescribed_time {X Y : M → T} (hx : SmoothFn I X) (hy : SmoothFn I Y) :
    SmoothFn I (fun m => prescribedTensor (ht m) (α m) f (q m) (P m) (X m) (Y m)) :=
  prescribed_varying (I:=I) (F:=fun _ => f) ht hτ hq hα hP (hf.along hP) hx hy

theorem vertical_time (i j : Fin 3) :
    SmoothFn I (fun m => vertMatrix (ht m) (α m) f (q m) (P m) i j) :=
  vertical_varying (I:=I) (F:=fun _ => f) ht hτ hq hα hP (hf.along hP) i j

theorem fullForm_time (x : M) (hd : (vertMatrix (ht x) (α x) f (q x) (P x)).det ≠ 0) :
    ContMDiffAt I 𝓘(ℝ,T →L[ℝ] T →L[ℝ] ℝ) ∞
      (fun m => fullForm (ht m) (α m) f (q m) (P m)) x :=
  fullForm_varying (I:=I) (F:=fun _ => f) ht hτ hq hα hP (hf.along hP) x hd

end Petersen.MetricFamily
