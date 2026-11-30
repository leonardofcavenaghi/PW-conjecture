import Petersen.SmoothFamily
import Petersen.IntrinsicCoordinates
import Petersen.FamilyCurvatureRegularity

/-! # Smooth genuine submersion metrics throughout the deformation germ -/

noncomputable section
namespace Petersen.MetricFamily
open Manifold SphereChart FlatCoordinates Filter Topology Metric Perturbation GaugeComparison
open scoped ContDiff
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100

/-- A smooth parameter taking values in a prescribed neighborhood and equal to
the original parameter near zero. -/
theorem bounded_parameter {U : Set ℝ} (hU : U ∈ 𝓝 0) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ σ =ᶠ[𝓝 0] id ∧ ∀ q, σ q ∈ U := by
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun q => b q*q,b.contDiff.mul contDiff_id,b.eventuallyEq_one.mono (fun q h => by simp [show b q=1 from h]),?_⟩
  intro q
  apply hball
  by_cases h : |q| ≤ r
  · rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg b.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans h
  · have he : b q=0 := b.zero_of_le_dist (by simpa only [Real.dist_eq,sub_zero] using (le_of_lt (lt_of_not_ge h)))
    simpa only [he,zero_mul] using (Metric.mem_closedBall_self hr.le : (0:ℝ) ∈ closedBall 0 r)

variable {t : ℝ} (ht : 0<t) (a : Amplitudes) {f : Total → CorrectionValues} (hf : SmoothCorrections f)

/-- A jointly smooth coordinate field for the actual Schur metric pulled
back by an arbitrary smooth sphere-product parametrization. -/
theorem deformation_chart {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hpos : ∀ q, FamilyPositive ht a f (σ q))
    (r : E₄ → Total) (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r) :
    ∃ G : Family, ContDiff ℝ ∞ G ∧ ∀ q,
      slice G q = paramTensor (smoothTotal ht a f (σ q) hf (hpos q)) r := by
  let P := Cheeger.ambientPoint ∘ r
  have hP : ContDiff ℝ ∞ P := contMDiff_iff_contDiff.mp (Cheeger.ambientPoint_smooth.comp hr)
  let D := fderiv ℝ P
  have hD : ContDiff ℝ ∞ D := hP.fderiv_right (m := ∞) (by simp)
  let B := fun z : Space => fullForm ht a f (σ z.1) (r z.2)
  have hB : ContDiff ℝ ∞ B := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    apply contMDiffAt_iff_contDiffAt.mp
    exact fullForm_smoothAt ht a f hf (hσ.comp contDiff_fst).contMDiff
      (hr.comp contDiff_snd.contMDiff) z ((hpos _ _).isUnit_det.ne_zero)
  let G (z : Space) := (B z).bilinearComp (D z.2) (D z.2)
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
    change fullForm ht a f (σ q) (r x) (D x v) (D x w) = _
    rw [show D x = (Cheeger.ambientD (r x)).comp (mfderiv 𝓘(ℝ,E₄) totalModel r x) from he]
    rfl

include hf in
/-- One family consists of genuine smooth Riemannian submersion metrics.
Its coordinate metric fields vary smoothly jointly in the parameter and
position, and near zero it realizes the manuscript's prescribed polynomial. -/
theorem smooth_deformation :
    ∃ (g : ℝ → TotalMetric) (b : ℝ → BaseMetric),
      (∀ q, ProjectionSubmersion (g q) (b q)) ∧
      (∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y = assembled ht a f q p X Y) ∧
      (∀ p X Y, (g 0).inner p X Y = (Cheeger.totalMetric ht).inner p X Y) ∧
      (∀ (r : E₄ → Total), ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r →
        ∃ G : Family, ContDiff ℝ ∞ G ∧ ∀ q, slice G q = paramTensor (g q) r) := by
  obtain ⟨σ,hσ,hid,hpos⟩ := bounded_parameter (U := {q | FamilyPositive ht a f q}) (eventually_vert_positive ht a hf)
  refine ⟨fun q => smoothTotal ht a f (σ q) hf (hpos q),fun q => smoothBase ht a (σ q),
    fun q => smooth_projection ht a f (σ q) hf (hpos q),?_,?_,fun r hr => deformation_chart ht a hf hσ hpos r hr⟩
  · filter_upwards [hid] with q hq p X Y
    exact (smoothTotal_assembled ht a f (σ q) hf (hpos q) p X Y).trans (congrArg (fun v => assembled ht a f v p X Y) hq)
  · intro p X Y
    rw [smoothTotal_assembled,hid.eq_of_nhds]
    exact assembled_zero ht a f p X Y

end Petersen.MetricFamily
