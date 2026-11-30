import Petersen.IntrinsicAxisCurvature
import Petersen.CertificateGlobalRayY
import Petersen.BackgroundCurvatureTransport

/-! # Intrinsic curvature in the quarter-turned axial test -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open BackgroundCurvature CheegerCurvature MetricFamily SphereChart Manifold Filter Topology
open scoped ContDiff Matrix
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100

private theorem quarterTurn_bijective : Function.Bijective quarterTurn := by
  have hi : Function.Injective quarterTurn := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply dotProduct_self_eq_zero.mp
    rw [← quarterTurn_dot,hx,zero_dotProduct]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f := quarterTurn.toLinearMap)).mp hi⟩

def quarterIsometry : Orthogonal :=
  let A := LinearEquiv.ofBijective quarterTurn.toLinearMap quarterTurn_bijective
  let L := Cheeger.coords.toLinearEquiv.trans (A.trans Cheeger.coords.symm.toLinearEquiv)
  L.isometryOfInner fun x y => by
    rw [Cheeger.inner_coords,Cheeger.inner_coords]
    change Cheeger.coords (Cheeger.coords.symm (quarterTurn (Cheeger.coords x))) ⬝ᵥ
      Cheeger.coords (Cheeger.coords.symm (quarterTurn (Cheeger.coords y))) = _
    rw [Cheeger.coords.apply_symm_apply,Cheeger.coords.apply_symm_apply,quarterTurn_dot]

theorem quarter_isometry_map : totalMap quarterIsometry = quarterManifold := rfl

def yChartChange {c s : ℝ} (h : c^2+s^2=1) :=
  (chartChange h).trans (tangentChange quarterIsometry (center h))

private theorem yParam {c s : ℝ} (h : c^2+s^2=1) :
    radialParam (quarterManifold (center h)) ∘ yChartChange h = quarterManifold ∘ param h := by
  funext x
  exact radial_map quarterIsometry (center h) (chartChange h x)

private theorem quarter_manifold_smooth : ContMDiff totalModel totalModel ∞ quarterManifold :=
  quarterSphere_smooth.prodMap quarterSphere_smooth

theorem intrinsic_axis_y {c s z : ℝ} (h : GenericAngle c s z) (q : ℝ) (g : TotalMetric)
    (hg : ∀ p X Y, g.inner p X Y = assembled (t:=1) (by norm_num) pureAmplitudes uncorrected q p X Y)
    (x y : Vec) :
    let hc : c^2+s^2=1 := by linarith only [h.cos_sq,h.sin_sq]
    curvatureNumerator g (quarterManifold (center hc)) (yChartChange hc (vector x)) (yChartChange hc (vector y)) =
      rayCurvature .y c s q x y := by
  have hc : c^2+s^2=1 := by linarith only [h.cos_sq,h.sin_sq]
  let L := yChartChange hc
  let p := quarterManifold (center hc)
  let G := fun x : E₄ => (radialField g p (L x)).bilinearComp L.toContinuousLinearMap L.toContinuousLinearMap
  have hG : ContDiff ℝ ∞ G := by
    apply contDiff_clm_apply_iff.mpr
    intro a
    apply contDiff_clm_apply_iff.mpr
    intro b
    change ContDiff ℝ ∞ (fun x => radialField g p (L x) (L a) (L b))
    exact (((radialField_smooth g p).comp L.contDiff).clm_apply
      (contDiff_const (c := L a))).clm_apply (contDiff_const (c := L b))
  have he : FlatCoordinates.tensor G = ChartCurvature.pull L (radialField g p) := by
    funext a b d
    simp [FlatCoordinates.tensor,G,ChartCurvature.pull,L.fderiv]
  have hfield (a b d : E₄) : G a b d = g.inner ((quarterManifold ∘ param hc) a)
      (mfderiv 𝓘(ℝ,E₄) totalModel (quarterManifold ∘ param hc) a b)
      (mfderiv 𝓘(ℝ,E₄) totalModel (quarterManifold ∘ param hc) a d) := by
    change FlatCoordinates.tensor G a b d = _
    rw [he,pull_radial_apply g p L]
    change g.inner _ _ _ = _
    rw [show radialParam p ∘ L = quarterManifold ∘ param hc from yParam hc]
  dsimp only
  rw [← radial_curvature_in_frame,← he]
  apply curvature_of_assembled_ray_germs hG _ .y c s q _ x y
  · intro a b d
    rw [hfield,hfield,g.symm]
  · intro d i j
    filter_upwards [rayVertical_eventually_unit h d] with t ht
    let a := t • vector d
    have hD := mfderiv_comp a (quarter_manifold_smooth.mdifferentiable (by simp) _)
      ((param_smooth hc).mdifferentiable (by simp) _)
    rw [quarterManifold_differential] at hD
    have hy := chartSchurMetric_y_global hc d t q ht i j
    simp only [yPoint,yColumn,rayManifoldPoint_param,manifoldColumn_param] at hy
    change G a (axis i) (axis j) = _
    rw [hfield,hD,hg]
    let X := (quarterColumnD (param hc a)) (mfderiv 𝓘(ℝ,E₄) totalModel (param hc) a (axis i))
    let Y := (quarterColumnD (param hc a)) (mfderiv 𝓘(ℝ,E₄) totalModel (param hc) a (axis j))
    exact (congrArg (fun p : Petersen.Total =>
      assembled (t:=1) (by norm_num) pureAmplitudes uncorrected q (quarterManifold p) X Y)
      (rayManifoldPoint_param hc d t).symm).trans hy.symm

/-- The same submersion metric realizes both normalized axial charts, at
all generic phases and on every tangent pair. -/
theorem eventually_intrinsic_axes : ∀ᶠ q in 𝓝 (0:ℝ), ∃ (g : TotalMetric) (b : BaseMetric),
    ProjectionSubmersion g b ∧ ∀ c s z (h : GenericAngle c s z) (x y : Vec),
    let hc : c^2+s^2=1 := by linarith only [h.cos_sq,h.sin_sq]
    curvatureNumerator g (center hc) (chartChange hc (vector x)) (chartChange hc (vector y)) =
      rayCurvature .x c s q x y ∧
    curvatureNumerator g (quarterManifold (center hc)) (yChartChange hc (vector x)) (yChartChange hc (vector y)) =
      rayCurvature .y c s q x y := by
  have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  filter_upwards [eventually_realized (t:=1) (by norm_num) pureAmplitudes (f:=uncorrected) hf] with q hq
  obtain ⟨g,b,hp,hg,_⟩ := hq
  exact ⟨g,b,hp,fun _ _ _ h x y => ⟨intrinsic_axis_x h q g hg x y,intrinsic_axis_y h q g hg x y⟩⟩

end Petersen.Certificate.BackgroundJets
