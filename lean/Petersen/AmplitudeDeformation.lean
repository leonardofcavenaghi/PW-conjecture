import Petersen.AmplitudeRegularity

/-! # The four-parameter family before the cubic correction -/

noncomputable section
namespace Petersen.MetricFamily
open Manifold SphereChart FlatCoordinates Filter Topology Metric Perturbation GaugeComparison
open scoped ContDiff
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100

/-- Smoothly restrict the amplitude to a ball where all vertical forms are positive. -/
theorem bounded_parameters {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {U : Set A} (hU : U ∈ 𝓝 0) :
    ∃ σ : A → A, ContDiff ℝ ∞ σ ∧ σ =ᶠ[𝓝 0] id ∧ ∀ v, σ v ∈ U := by
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let b : ContDiffBump (0:A) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun v => b v • v,b.contDiff.smul contDiff_id,
    b.eventuallyEq_one.mono (fun v h => by simp [show b v=1 from h]),?_⟩
  intro v
  apply hball
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases h : ‖v‖ ≤ r
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans h
  · have he : b v=0 := b.zero_of_le_dist (by simpa only [dist_zero_right] using (le_of_lt (lt_of_not_ge h)))
    simpa only [he,zero_smul,norm_zero] using hr.le

variable {t : ℝ} (ht : 0<t) {f : Total → CorrectionValues} (hf : SmoothCorrections f)

/-- A jointly smooth coordinate field for the actual Schur metric pulled
back by an arbitrary smooth sphere-product parametrization. -/
theorem amplitude_chart {σ : AmplitudeSpace → AmplitudeSpace} (hσ : ContDiff ℝ ∞ σ) (hpos : ∀ q, FamilyPositive ht (amplitudes (σ q)) f 1)
    (r : E₄ → Total) (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r) :
    ∃ G : AmplitudeSpace × E₄ → Form, ContDiff ℝ ∞ G ∧ ∀ q,
      parameterSlice G q = paramTensor (smoothTotal ht (amplitudes (σ q)) f 1 hf (hpos q)) r := by
  let P := Cheeger.ambientPoint ∘ r
  have hP : ContDiff ℝ ∞ P := contMDiff_iff_contDiff.mp (Cheeger.ambientPoint_smooth.comp hr)
  let D := fderiv ℝ P
  have hD : ContDiff ℝ ∞ D := hP.fderiv_right (m := ∞) (by simp)
  let B := fun z : AmplitudeSpace × E₄ => fullForm ht (amplitudes (σ z.1)) f 1 (r z.2)
  have hB : ContDiff ℝ ∞ B := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    apply contMDiffAt_iff_contDiffAt.mp
    exact fullForm_amplitudes ht (amplitude_components (hσ.comp contDiff_fst).contMDiff) hf
      (hr.comp contDiff_snd.contMDiff) z ((hpos _ _).isUnit_det.ne_zero)
  let G (z : AmplitudeSpace × E₄) := (B z).bilinearComp (D z.2) (D z.2)
  refine ⟨G,?_,?_⟩
  · apply (contDiff_clm_apply_iff (𝕜:=ℝ)).mpr; intro v
    apply (contDiff_clm_apply_iff (𝕜:=ℝ)).mpr; intro w
    exact (hB.clm_apply ((hD.comp contDiff_snd).clm_apply (contDiff_const (c:=v)))).clm_apply
      ((hD.comp contDiff_snd).clm_apply (contDiff_const (c:=w)))
  · intro q
    funext x v w
    have he := mfderiv_comp x (Cheeger.ambientPoint_smooth.mdifferentiable (by simp) (r x))
      (hr.mdifferentiable (by simp) x)
    rw [mfderiv_eq_fderiv,Cheeger.ambientD_eq] at he
    change fullForm ht (amplitudes (σ q)) f 1 (r x) (D x v) (D x w) = _
    rw [show D x = (Cheeger.ambientD (r x)).comp (mfderiv 𝓘(ℝ,E₄) totalModel r x) from he]
    rfl

include hf in
/-- With zero cubic correction, the assembled metrics on every amplitude ray
belong to one jointly smooth four-parameter family of submersions. -/
theorem amplitude_deformation (hχ : ∀ p, (f p).chi = 0) :
    ∃ (g : AmplitudeSpace → TotalMetric) (b : AmplitudeSpace → BaseMetric),
      (∀ v, ProjectionSubmersion (g v) (b v)) ∧
      (∀ v : AmplitudeSpace, ∀ᶠ q : ℝ in 𝓝 0, ∀ p X Y,
        (g (q • v)).inner p X Y = assembled ht (amplitudes v) f q p X Y) ∧
      (∀ p X Y, (g 0).inner p X Y = (Cheeger.totalMetric ht).inner p X Y) ∧
      (∀ (r : E₄ → Total), ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r →
        ∃ G : AmplitudeSpace × E₄ → Form, ContDiff ℝ ∞ G ∧ ∀ v, parameterSlice G v = paramTensor (g v) r) := by
  obtain ⟨σ,hσ,hid,hpos⟩ := bounded_parameters (U := {v | FamilyPositive ht (amplitudes v) f 1})
    (eventually_amplitudes_positive ht hf hχ)
  let g v := smoothTotal ht (amplitudes (σ v)) f 1 hf (hpos v)
  have rays (v : AmplitudeSpace) : ∀ᶠ q : ℝ in 𝓝 0, ∀ p X Y,
      (g (q • v)).inner p X Y = assembled ht (amplitudes v) f q p X Y := by
    have hc : Tendsto (fun q : ℝ => q • v) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq,zero_smul] using (continuous_id.smul (continuous_const (y := v))).tendsto (0:ℝ)
    filter_upwards [hc.eventually hid] with q hq p X Y
    rw [show (g (q • v)).inner p X Y = _ from smoothTotal_assembled ht _ f 1 hf _ p X Y]
    change σ (q • v) = q • v at hq
    rw [hq,assembled_amplitude_smul ht v hχ,one_mul]
  refine ⟨g,fun v => smoothBase ht (amplitudes (σ v)) 1,
    fun v => smooth_projection ht _ f 1 hf (hpos v),rays,?_,fun r hr => amplitude_chart ht hf hσ hpos r hr⟩
  intro p X Y
  have h := (rays 0).self_of_nhds p X Y
  simpa only [zero_smul,assembled_zero] using h

end Petersen.MetricFamily
