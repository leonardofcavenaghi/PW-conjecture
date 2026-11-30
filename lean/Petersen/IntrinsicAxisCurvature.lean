import Petersen.AssembledCurvatureComponents
import Petersen.CertificateGlobalRay
import Petersen.BackgroundCurvatureFrame
import Petersen.SmoothFamily

/-! # The axial chart curvature of the actual assembled metric -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open BackgroundCurvature CheegerCurvature MetricFamily SphereChart Manifold Filter Topology
open scoped ContDiff

theorem rayManifoldPoint_param {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t : ℝ) :
    rayManifoldPoint h d t = param h (t • vector d) := by
  have he : Cheeger.ambientPoint (rayManifoldPoint h d t) =
      Cheeger.ambientPoint (param h (t • vector d)) := by
    rw [rayManifoldPoint_ambient,param_ambient,vector_eq]
    rfl
  exact Prod.ext (Subtype.ext (Cheeger.coords.injective (congrArg Prod.fst he)))
    (Subtype.ext (Cheeger.coords.injective (congrArg Prod.snd he)))

theorem manifoldColumn_param {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 4) :
    manifoldColumn h d t i = mfderiv 𝓘(ℝ,E₄) totalModel (param h) (t • vector d) (axis i) := by
  apply Cheeger.ambientD_injective (param h (t • vector d))
  have he := ambient_manifoldColumn h d t i
  change Cheeger.ambientD (rayManifoldPoint h d t) (manifoldColumn h d t i) = _ at he
  rw [rayManifoldPoint_param] at he
  exact he.trans (param_column h d i t).symm

def rayCurvature (ax : Axis) (c s q : ℝ) (x y : Vec) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, area x y (pairs i).1 (pairs i).2 * area x y (pairs j).1 (pairs j).2 *
    rayRiemann ax c s q (pairs i).1 (pairs i).2 (pairs j).1 (pairs j).2

/-- At every generic angle, the four-index curvature calculated from the
Schur metric rays gives the intrinsic curvature on every tangent pair for
any genuine metric realizing the specified blocks. -/
theorem intrinsic_axis_x {c s z : ℝ} (h : GenericAngle c s z) (q : ℝ) (g : TotalMetric)
    (hg : ∀ p X Y, g.inner p X Y = assembled (t:=1) (by norm_num) pureAmplitudes uncorrected q p X Y)
    (x y : Vec) :
    let hc : c^2+s^2=1 := by linarith only [h.cos_sq,h.sin_sq]
    curvatureNumerator g (center hc) (chartChange hc (vector x)) (chartChange hc (vector y)) =
      rayCurvature .x c s q x y := by
  have hc : c^2+s^2=1 := by linarith only [h.cos_sq,h.sin_sq]
  dsimp only
  rw [← radial_curvature_in_frame,← field_pull]
  apply curvature_of_assembled_ray_germs (field_smooth g hc) _ .x c s q _ x y
  · intro a b d
    rw [field_actual,field_actual,g.symm]
  · intro d i j
    filter_upwards [rayVertical_eventually_unit h d] with t ht
    have he := chartSchurMetric_x_global hc d t q ht i j
    change field g hc (t • vector d) (axis i) (axis j) = _
    rw [rayManifoldPoint_param,manifoldColumn_param,manifoldColumn_param] at he
    rw [field_actual,hg,he]

/-- The intrinsic identification is realized by actual submersion metrics
on one interval of deformation parameters shared by all generic angles. -/
theorem eventually_intrinsic_axis_x : ∀ᶠ q in 𝓝 (0:ℝ), ∃ (g : TotalMetric) (b : BaseMetric),
    ProjectionSubmersion g b ∧ ∀ c s z (h : GenericAngle c s z) (x y : Vec),
    let hc : c^2+s^2=1 := by linarith only [h.cos_sq,h.sin_sq]
    curvatureNumerator g (center hc) (chartChange hc (vector x)) (chartChange hc (vector y)) =
      rayCurvature .x c s q x y := by
  have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  filter_upwards [eventually_realized (t:=1) (by norm_num) pureAmplitudes (f:=uncorrected) hf] with q hq
  obtain ⟨g,b,hp,hg,_⟩ := hq
  exact ⟨g,b,hp,fun _ _ _ h x y => intrinsic_axis_x h q g hg x y⟩

end Petersen.Certificate.BackgroundJets
