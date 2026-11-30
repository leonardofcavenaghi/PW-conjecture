import Petersen.DiagonalTestGlobal
import Petersen.CertificateMetricCurvature
import Petersen.IntrinsicAxisCurvature

/-! # The genuine intrinsic curvature of each normalized diagonal test -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open BackgroundCurvature MetricFamily SphereChart Manifold Filter Topology
open scoped ContDiff
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100

theorem orthogonal_smooth (R : Orthogonal) : ContMDiff totalModel totalModel ∞ (totalMap R) := by
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ (sphereMap R) :=
    (R.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.comp contMDiff_coe_sphere).codRestrict_sphere
      (n := 2) fun p => (sphereMap R p).property
  exact hs.prodMap hs

theorem orthogonal_differential (R : Orthogonal) (p : Petersen.Total) :
    mfderiv totalModel totalModel (totalMap R) p = (tangentChange R p).toContinuousLinearMap := by
  have hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ (radialParam p) :=
    (inverseChart_smooth _).comp productChange_smooth.contMDiff
  have hD := mfderiv_comp (0:E₄) ((orthogonal_smooth R).mdifferentiable (by simp) _)
    (hr.mdifferentiable (by simp) _)
  have he : totalMap R ∘ radialParam p = radialParam (totalMap R p) ∘ tangentChange R p :=
    funext fun x => (radial_map R p x).symm
  have hid : mfderiv 𝓘(ℝ,E₄) totalModel (radialParam p) 0 = ContinuousLinearMap.id ℝ E₄ :=
    radialParam_framed_derivative p (ContinuousLinearEquiv.refl ℝ E₄)
  rw [he,radialParam_framed_derivative,radialParam_zero,hid] at hD
  exact hD.symm

def rotatedChart (R : Orthogonal) {c s : ℝ} (h : c^2+s^2=1) :=
  (chartChange h).trans (tangentChange R (center h))

/-- Coordinate-ray curvature of a metric on a rotated normalized chart
equals its intrinsic curvature on every tangent pair. -/
theorem intrinsic_rotated_ray {c s : ℝ} (h : c^2+s^2=1) (R : Orthogonal)
    (F : RayMetric) (q : ℝ) (g : TotalMetric)
    (hray : ∀ d i j, ∀ᶠ t in 𝓝 (0:ℝ), g.inner (totalMap R (rayManifoldPoint h d t))
      (tangentChange R (rayManifoldPoint h d t) (manifoldColumn h d t i))
      (tangentChange R (rayManifoldPoint h d t) (manifoldColumn h d t j)) = F d t q i j)
    (x y : Vec) :
    curvatureNumerator g (totalMap R (center h)) (rotatedChart R h (vector x)) (rotatedChart R h (vector y)) =
      jetNumerator (spatialJet F q) (fun i j => (centerGram F q)⁻¹ i j) x y := by
  let L := rotatedChart R h
  let p := totalMap R (center h)
  let G := fun x : E₄ => (radialField g p (L x)).bilinearComp L.toContinuousLinearMap L.toContinuousLinearMap
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_clm_apply_iff.mpr; intro a
    apply contDiff_clm_apply_iff.mpr; intro b
    change ContDiff ℝ ∞ (fun x => radialField g p (L x) (L a) (L b))
    exact (((radialField_smooth g p).comp L.contDiff).clm_apply
      (contDiff_const (c := L a))).clm_apply (contDiff_const (c := L b))
  have he : FlatCoordinates.tensor G = ChartCurvature.pull L (radialField g p) := by
    funext a b d
    simp [FlatCoordinates.tensor,G,ChartCurvature.pull,L.fderiv]
  have hparam : radialParam p ∘ L = totalMap R ∘ param h :=
    funext fun v => radial_map R (center h) (chartChange h v)
  have hfield (a b d : E₄) : G a b d = g.inner ((totalMap R ∘ param h) a)
      (mfderiv 𝓘(ℝ,E₄) totalModel (totalMap R ∘ param h) a b)
      (mfderiv 𝓘(ℝ,E₄) totalModel (totalMap R ∘ param h) a d) := by
    change FlatCoordinates.tensor G a b d = _
    rw [he,pull_radial_apply g p L,hparam]
  rw [← radial_curvature_in_frame,←he]
  apply curvature_of_ray_metric hG _ _ x y
  · intro a b d
    rw [hfield,hfield,g.symm]
  · intro d i j
    filter_upwards [hray d i j] with t ht
    let a := t • vector d
    have hD := mfderiv_comp a ((orthogonal_smooth R).mdifferentiable (by simp) _)
      ((param_smooth h).mdifferentiable (by simp) _)
    rw [orthogonal_differential] at hD
    change G a (axis i) (axis j) = _
    rw [hfield,hD]
    rw [rayManifoldPoint_param,manifoldColumn_param,manifoldColumn_param] at ht
    exact ht

theorem intrinsic_diagonal {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (q : ℝ) (g : TotalMetric)
    (hg : ∀ p X Y, g.inner p X Y = assembled (t:=1) (by norm_num) a.amplitudes uncorrected q p X Y)
    (x y : Vec) :
    let hc : c^2+s^2=1 := by linarith only [h.cos_sq,h.sin_sq]
    curvatureNumerator g (totalMap a.axes.rotation (center hc))
      (rotatedChart a.axes.rotation hc (vector x)) (rotatedChart a.axes.rotation hc (vector y)) =
      jetNumerator (spatialJet (normalizedDiagMetric a c s) q) (fun i j => (centerGram (normalizedDiagMetric a c s) q)⁻¹ i j) x y := by
  dsimp only
  apply intrinsic_rotated_ray
  intro d i j
  filter_upwards [rayVertical_eventually_unit h d] with t ht
  rw [hg]
  exact (normalizedDiagMetric_global a _ d t q ht i j).symm

end Petersen.Certificate.BackgroundJets
