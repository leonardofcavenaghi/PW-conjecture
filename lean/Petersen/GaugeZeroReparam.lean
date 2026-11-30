import Petersen.RotationReferenceField

/-! # The zero-plane graph with independently chosen source and target coordinates -/

noncomputable section
open Filter Topology Matrix
open scoped ContDiff
namespace Petersen.GaugeComparison
open FlatCoordinates ChartCurvature LinearCoordinates RotationExpansion
variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]

private def linearMetric (A : E₄ ≃L[ℝ] E₄) (G : MetricField) : MetricField := fun x =>
  (G (A x)).bilinearComp A.toContinuousLinearMap A.toContinuousLinearMap

private theorem linear_tensor (A : E₄ ≃L[ℝ] E₄) (G : MetricField) :
    tensor (linearMetric A G) = pull A G := by funext x u v; simp [linearMetric,pull,tensor,A.fderiv]

/-- For a smooth pullback into a target chart, the undeformed differential
may be any invertible frame change. The normal complement refers to the
chosen source coordinates. -/
theorem stationary_pullback_frame {G : MetricField} (hG : ContDiff ℝ ∞ G) (hsy : ∀ y a b, G y a b = G y b a)
    (X Y : E₄) (hn : IsUnit (metricMatrix (tensor G) 0).det)
    (Q : E₄ →L[ℝ] N) (I : N →L[ℝ] E₄) (hQI : Q.comp I = ContinuousLinearMap.id ℝ N)
    (hX : Q X = 0) (hY : Q Y = 0) (A : E₄ ≃L[ℝ] E₄)
    (hpos : ∀ a b, 0 ≤ coordinateCurvature (tensor G) 0 a b)
    (hzero : ∀ a b, Q a = 0 → Q b = 0 → coordinateCurvature (tensor G) 0 (A a) (A b) = 0)
    (F : Space → E₄) (hF : ContDiff ℝ ∞ F) (h0 : ∀ᶠ s in 𝓝 0, F (s,0) = 0)
    (hA : fderiv ℝ (fun y => F (0,y)) 0 = A.toContinuousLinearMap) :
    let v := graphCurvature (pullField G F) 0 X Y (graphFirst I) (graphSecond I)
    ∃ ψ : ℝ → N × N, ψ 0 = 0 ∧ ContDiffAt ℝ 1 ψ 0 ∧ ∀ᶠ s in 𝓝 0,
      normalDifferential v (s,ψ s) = 0 ∧ v (s,ψ s) = 0 ∧ ∀ z, 0 ≤ v (s,z) := by
  let M := linearMetric A G
  let K := fun q : Space => A.symm (F q)
  have hK : ContDiff ℝ ∞ K := A.symm.contDiff.comp hF
  have hM : ContDiff ℝ ∞ M := by
    apply (contDiff_clm_apply_iff (𝕜 := ℝ)).mpr; intro x
    apply (contDiff_clm_apply_iff (𝕜 := ℝ)).mpr; intro y
    exact ((hG.comp A.contDiff).clm_apply contDiff_const).clm_apply contDiff_const
  have hK' (s : ℝ) (x : E₄) : fderiv ℝ (fun y => K (s,y)) x =
      A.symm.toContinuousLinearMap.comp (fderiv ℝ (fun y => F (s,y)) x) :=
    (A.symm.hasFDerivAt.comp x (((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x).hasFDerivAt)).fderiv
  have hK₀ : fderiv ℝ (fun y => K (0,y)) 0 = ContinuousLinearMap.id ℝ E₄ := by
    rw [hK',hA]; exact ContinuousLinearMap.ext fun x => A.symm_apply_apply x
  have hMK (s : ℝ) : slice (pullField G F) s = pull (fun y => K (s,y)) M := by
    rw [pullField_slice hF]
    funext x u v
    simp [pull,hK',M,K,linearMetric]
  have hcurv (u v : E₄) : coordinateCurvature (tensor M) 0 u v = coordinateCurvature (tensor G) 0 (A u) (A v) := by
    rw [show tensor M = _ from linear_tensor A G]
    exact LinearCoordinates.curvature_pull_zero A (hG.differentiable (by simp) _) _ _
  have hnM : IsUnit (metricMatrix (tensor M) 0).det := by
    rw [show tensor M = _ from linear_tensor A G,matrix_pull,A.map_zero,det_mul,det_mul,det_transpose]
    have hP : IsUnit (basisChange A).det := A.toLinearEquiv.isUnit_det coordBasis coordBasis
    exact (hP.mul hn).mul hP
  apply stationary_pullback_zero (pullField_smooth hG hF) hM (fun x u v => hsy (A x) (A u) (A v)) 0 X Y hnM
    Q I hQI hX hY (fun a b => (hcurv _ _).symm ▸ hpos _ _)
    (fun a b ha hb => (hcurv _ _).trans (hzero _ _ ha hb)) (fun s y => K (s,y))
  · filter_upwards [h0] with s hs
    refine ⟨hK.comp (contDiff_const.prodMk contDiff_id),by simp [K,hs],?_⟩
    intro u v; rw [hMK]
  · simp only [movingDerivative_eq hK]
    exact ((movingDerivative_smooth hK).comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr (le_top (a := (1:ℕ∞))))
  · exact hK₀

end Petersen.GaugeComparison
