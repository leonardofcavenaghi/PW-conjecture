import Petersen.CenteredCoordinates

/-! # A smooth coordinate metric field representing the actual rotating pullback -/

noncomputable section
open Manifold Filter Topology
open scoped ContDiff
namespace Petersen.RotationExpansion
open SphereChart FlatCoordinates GaugeComparison
local notation "T" => Background.Total
local notation "V" => Background.Vec

def movingDerivative (F : Space → E₄) (q : Space) := (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ E₄)

theorem movingDerivative_eq {F : Space → E₄} (hF : ContDiff ℝ ∞ F) (s : ℝ) (y : E₄) :
    fderiv ℝ (fun z => F (s,z)) y = movingDerivative F (s,y) :=
  ((hF.differentiable (by simp) _).hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).fderiv

theorem movingDerivative_smooth {F : Space → E₄} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (movingDerivative F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

def pullField (G : MetricField) (F : Space → E₄) : Family := fun q =>
  (G (F q)).bilinearComp (movingDerivative F q) (movingDerivative F q)

theorem pullField_smooth {G : MetricField} (hG : ContDiff ℝ ∞ G) {F : Space → E₄} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (pullField G F) := by
  apply (contDiff_clm_apply_iff (𝕜 := ℝ)).mpr; intro a
  apply (contDiff_clm_apply_iff (𝕜 := ℝ)).mpr; intro b
  exact ((hG.comp hF).clm_apply ((movingDerivative_smooth hF).clm_apply contDiff_const)).clm_apply
    ((movingDerivative_smooth hF).clm_apply contDiff_const)

theorem pullField_slice {F : Space → E₄} (hF : ContDiff ℝ ∞ F) (G : MetricField) (s : ℝ) :
    slice (pullField G F) s = ChartCurvature.pull (fun z => F (s,z)) G := by
  funext y a b
  simp [slice,pullField,ChartCurvature.pull,movingDerivative_eq hF]

/-- The actual metric pullback in the fixed stereographic coordinate chart. -/
def rotatingChart (L : T → V) {t : ℝ} (ht : 0<t) (p : Total) (s : ℝ) (x a b : E₄) :=
  let ψ := (extChartAt totalModel p).symm
  let D := mfderiv 𝓘(ℝ,E₄) totalModel ψ x
  (Cheeger.totalMetric ht).inner (sphereAct L s (ψ x))
    (mfderiv totalModel totalModel (sphereAct L s) (ψ x) (D a))
    (mfderiv totalModel totalModel (sphereAct L s) (ψ x) (D b))

set_option maxHeartbeats 1800000 in
theorem reference_field {L : T → V} (hL : ContDiff ℝ ∞ L) {t : ℝ} (ht : 0<t) (p : Total) :
    let G := chartField (Cheeger.totalMetric ht) p
    ∃ F : Space → E₄, ContDiff ℝ ∞ F ∧ (∀ᶠ s in 𝓝 0, F (s,0) = 0) ∧
      fderiv ℝ (fun y => F (0,y)) 0 = ContinuousLinearMap.id ℝ E₄ ∧
      ∀ᶠ s in 𝓝 0, ∀ᶠ y in 𝓝 0, ∀ a b, slice (pullField G F) s y a b = rotatingChart L ht p s y a b := by
  obtain ⟨F,hF,hgerm,hJ⟩ := centered_coordinate_germ hL p
  refine ⟨F,hF,hgerm.mono (fun _ h => h.1),hJ,?_⟩
  let ψ := (extChartAt totalModel p).symm
  filter_upwards [hgerm] with s hs
  have hFs : ContDiff ℝ ∞ (fun y => F (s,y)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hctr : ContMDiff totalModel totalModel ∞ (centered L p s) :=
    (sphereAct_smooth contDiff_const s).comp (sphereAct_smooth hL s)
  filter_upwards [hs.2.eventuallyEq_nhds] with y hy
  intro a b
  have he : (ψ ∘ (fun z => F (s,z))) =ᶠ[𝓝 y] centered L p s ∘ ψ := hy
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,E₄)) (I' := totalModel)
  rw [mfderiv_comp y ((inverseChart_smooth p).mdifferentiable (by simp) _) (hFs.contMDiff.mdifferentiable (by simp) _),
    mfderiv_comp y (hctr.mdifferentiable (by simp) _) ((inverseChart_smooth p).mdifferentiable (by simp) _),
    mfderiv_eq_fderiv] at hd
  have da (v : E₄) : mfderiv 𝓘(ℝ,E₄) totalModel ψ (F (s,y)) (fderiv ℝ (fun z => F (s,z)) y v) =
      mfderiv totalModel totalModel (centered L p s) (ψ y) (mfderiv 𝓘(ℝ,E₄) totalModel ψ y v) :=
    congrArg (fun m : E₄ →L[ℝ] E₄ => m v) hd
  rw [pullField_slice hF]
  change (Cheeger.totalMetric ht).inner (ψ (F (s,y)))
    (mfderiv 𝓘(ℝ,E₄) totalModel ψ (F (s,y)) (fderiv ℝ (fun z => F (s,z)) y a))
    (mfderiv 𝓘(ℝ,E₄) totalModel ψ (F (s,y)) (fderiv ℝ (fun z => F (s,z)) y b)) = _
  rw [da a,da b,show ψ (F (s,y)) = centered L p s (ψ y) from he.eq_of_nhds]
  exact centered_metric hL p (ψ y) s _ _ ht

end Petersen.RotationExpansion
