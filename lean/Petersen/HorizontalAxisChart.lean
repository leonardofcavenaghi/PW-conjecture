import Petersen.HorizontalAxisRegularity

/-! # Smooth coordinate germs for the variable horizontal-axis family -/

noncomputable section
namespace Petersen.HorizontalAxis
open Perturbation MetricFamily Background GaugeComparison Manifold Filter Topology
open scoped ContDiff
local notation "T" => Background.Total
abbrev Parameters := ℝ × Vec

/-- The parameters are c and the d-axis vector. The latter may be restricted
to the horizontal plane after taking derivatives. -/
def chart {t : ℝ} (ht : 0<t) (r : E₄ → Petersen.Total) (z : Parameters × E₄) : Form :=
  let P := Cheeger.ambientPoint ∘ r
  let D := fderiv ℝ P z.2
  (form (P z.2) ht z.1.1 z.1.2 1).bilinearComp D D

/-- A single smooth representative agrees with the true coordinate metric
near zero amplitude and a given point. Its spatial derivatives therefore
give the curvature on every nearby parameter slice. -/
theorem chart_germ {t : ℝ} (ht : 0<t) (r : E₄ → Petersen.Total) (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r)
    (x : E₄) : ∃ G : Parameters × E₄ → Form, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 (0,x)] chart ht r := by
  let P := Cheeger.ambientPoint ∘ r
  have hs : ContDiff ℝ ∞ P := contMDiff_iff_contDiff.mp (Cheeger.ambientPoint_smooth.comp hr)
  let C (z : Parameters × E₄) := DiagonalAxes.vertical (P z.2).2 (prescribed (P z.2) ht z.1.1 z.1.2 1)
  have hP : ContDiff ℝ ∞ (fun z : Parameters × E₄ => P z.2) := hs.comp contDiff_snd
  have hC : Continuous (fun z => (C z).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (vertical_smooth ht hP.contMDiff contDiff_fst.snd.contMDiff contDiff_fst.fst.contMDiff contMDiff_const i j).continuous
  have hd : ∀ᶠ z in 𝓝 ((0:Parameters),x), (C z).det≠0 :=
    hC.continuousAt.eventually_ne (vertical_at_zero ht (r x)).ne_zero
  let B (z : Parameters × E₄) := form (P z.2) ht z.1.1 z.1.2 1
  have hB : ∀ᶠ z in 𝓝 ((0:Parameters),x), ContDiffAt ℝ ∞ B z :=
    hd.mono fun z hz => contMDiffAt_iff_contDiffAt.mp (form_smoothAt ht hP.contMDiff contDiff_fst.snd.contMDiff
      contDiff_fst.fst.contMDiff contMDiff_const z hz)
  obtain ⟨F,hF,he⟩ := RotationExpansion.smooth_extension B ((0:Parameters),x) hB
  let D (z : Parameters × E₄) := fderiv ℝ P z.2
  have hD : ContDiff ℝ ∞ D := (hs.fderiv_right (m:=∞) (by simp)).comp contDiff_snd
  refine ⟨fun z => (F z).bilinearComp (D z) (D z),?_,?_⟩
  · apply contDiff_clm_apply_iff.mpr; intro v
    apply contDiff_clm_apply_iff.mpr; intro w
    exact (hF.clm_apply (hD.clm_apply (contDiff_const (c:=v)))).clm_apply (hD.clm_apply (contDiff_const (c:=w)))
  · filter_upwards [he] with z hz
    rw [hz]; rfl

theorem chart_ambient_derivative (r : E₄ → Petersen.Total) (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r)
    (x : E₄) : fderiv ℝ (Cheeger.ambientPoint ∘ r) x = (Cheeger.ambientD (r x)).comp (mfderiv 𝓘(ℝ,E₄) totalModel r x) := by
  have he := mfderiv_comp x (Cheeger.ambientPoint_smooth.mdifferentiable (by simp) (r x)) (hr.mdifferentiable (by simp) x)
  rwa [mfderiv_eq_fderiv,Cheeger.ambientD_eq] at he

/-- Along the original axis the variable-vector chart recovers precisely the
coordinate field of the same genuine submersion metric. -/
theorem chart_ex {t : ℝ} (ht : 0<t) (c d q : ℝ) (r : E₄ → Petersen.Total)
    (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (hχ : ∀ p, (f p).chi=0) (hp : FamilyPositive ht ⟨0,0,c,d⟩ f q) :
    parameterSlice (chart ht r) (q*c,q • (d • Perturbation.ex)) =
      paramTensor (smoothTotal ht ⟨0,0,c,d⟩ f q hf hp) r := by
  funext x X Y
  change form (Cheeger.ambientPoint (r x)) ht (q*c) (q • (d • Perturbation.ex)) 1
    (fderiv ℝ (Cheeger.ambientPoint ∘ r) x X) (fderiv ℝ (Cheeger.ambientPoint ∘ r) x Y) = _
  rw [form_ray,form_ex (r x) ht c d q f (hχ _),chart_ambient_derivative r hr x]
  rfl

end Petersen.HorizontalAxis
