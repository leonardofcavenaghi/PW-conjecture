import Petersen.LatitudeFrame
import Petersen.BackgroundCurvatureFormula

/-! # Intrinsic background curvature in the latitude slice

The sphere points and the tangent vectors used here belong to the actual
tangent bundle of the metric in Theorem 1.1. Applying the global curvature
bound to them gives a phase-independent strict quadratic minimum.
-/

noncomputable section
open Matrix Filter Topology
open scoped Matrix ContDiff
namespace Petersen.Background.LatitudeSlice

private def ofUnit (v : Vec) (h : lengthSq v = 1) : Sphere₂ := by
  refine ⟨Cheeger.coords.symm v,?_⟩
  have hd : inner ℝ (Cheeger.coords.symm v) (Cheeger.coords.symm v) = 1 := by
    simpa only [Cheeger.inner_coords,Cheeger.coords.apply_symm_apply] using h
  rw [real_inner_self_eq_norm_sq] at hd
  rw [mem_sphere_zero_iff_norm]
  nlinarith only [hd,norm_nonneg (Cheeger.coords.symm v)]

def sphereBase {c s : ℝ} (h : c^2+s^2=1) (z : Normal) : Petersen.Total :=
  let k := horizontal (z 0)
  let l := height (z 0)
  let hF := valid_frame h (latitude_unit (z 0)) (z 1) (z 2) (z 3)
  (ofUnit (point c s k l).1 hF.1,ofUnit (point c s k l).2 hF.2.1)

theorem sphereBase_ambient {c s : ℝ} (h : c^2+s^2=1) (z : Normal) :
    Cheeger.ambientPoint (sphereBase h z) = point c s (horizontal (z 0)) (height (z 0)) :=
  Prod.ext (Cheeger.coords.apply_symm_apply _) (Cheeger.coords.apply_symm_apply _)

private theorem exists_flatVector (p : Petersen.Total) (w : Background.Total)
    (hw : tangent (Cheeger.ambientPoint p) w) : ∃ v : E₄, BackgroundCurvature.flatVector p v = w := by
  let S := cometricEquiv (Cheeger.ambientPoint p) (t := 1) (by norm_num)
  have ht : tangent (Cheeger.ambientPoint p) (S w) := (tangent_cometric_iff _ _ 1).mpr hw
  obtain ⟨v,hv⟩ := (Cheeger.ambientD_range p _).mpr ht
  exact ⟨v,(congrArg S.symm hv).trans (S.symm_apply_apply w)⟩

private def liftFlat (p : Petersen.Total) (w : Background.Total) (hw : tangent (Cheeger.ambientPoint p) w) : E₄ :=
  (exists_flatVector p w hw).choose

private theorem liftFlat_spec (p : Petersen.Total) (w : Background.Total) (hw : tangent (Cheeger.ambientPoint p) w) :
    BackgroundCurvature.flatVector p (liftFlat p w hw) = w := (exists_flatVector p w hw).choose_spec

private def liftedFrame {c s : ℝ} (h : c^2+s^2=1) (z : Normal) : E₄ × E₄ :=
  let p := sphereBase h z
  let k := horizontal (z 0)
  let l := height (z 0)
  let hw := (valid_frame h (latitude_unit (z 0)) (z 1) (z 2) (z 3)).2.2
  (liftFlat p (first c s k l (z 2)) (sphereBase_ambient h z ▸ hw.1),
   liftFlat p (second c s k l (z 1) (z 3)) (sphereBase_ambient h z ▸ hw.2))

/-- The curvature numerator on the actual manifold of the plane selected by
the latitude slice. -/
def intrinsicSlice {c s : ℝ} (h : c^2+s^2=1) (z : Normal) : ℝ :=
  curvatureNumerator (Cheeger.totalMetric (t := 1) (by norm_num)) (sphereBase h z)
    (liftedFrame h z).1 (liftedFrame h z).2

theorem intrinsicSlice_comparison {c s : ℝ} (h : c^2+s^2=1) (z : Normal) :
    sliceEnergy c s z / 2 ≤ intrinsicSlice h z ∧
      (intrinsicSlice h z = 0 ↔ sliceEnergy c s z = 0) := by
  have he := BackgroundCurvature.intrinsic_bracketEnergy (sphereBase h z) (liftedFrame h z).1 (liftedFrame h z).2
  dsimp only at he
  change _ ≤ intrinsicSlice h z ∧ (intrinsicSlice h z = 0 ↔ _) at he
  simpa only [liftedFrame,liftFlat_spec,sphereBase_ambient,sliceEnergy] using he

/-- The actual unnormalized curvature bounds the square of all four
normal coordinates, at every initial angle and with a single constant. -/
theorem intrinsicSlice_lower {c s : ℝ} (h : c^2+s^2=1) (z : Normal) (hz : |z 0| ≤ 1) :
    normalSize z / 24 ≤ intrinsicSlice h z := by
  linarith only [sliceEnergy_coercive h z hz,(intrinsicSlice_comparison h z).1]

theorem intrinsicSlice_zero {c s : ℝ} (h : c^2+s^2=1) : intrinsicSlice h 0 = 0 :=
  (intrinsicSlice_comparison h 0).2.mpr (sliceEnergy_zero h)

theorem intrinsicSlice_strict {c s : ℝ} (h : c^2+s^2=1) {z : Normal} (hz : |z 0| ≤ 1) (hne : z ≠ 0) :
    intrinsicSlice h 0 < intrinsicSlice h z := by
  rw [intrinsicSlice_zero]
  exact (div_pos (normalSize_pos hne) (by norm_num : (0:ℝ)<24)).trans_le (intrinsicSlice_lower h z hz)

theorem intrinsicSlice_smooth {c s : ℝ} (h : c^2+s^2=1) : ContDiff ℝ ∞ (intrinsicSlice h) := by
  have he : intrinsicSlice h = fun z =>
      let k := horizontal (z 0)
      let l := height (z 0)
      BackgroundCurvature.ambientNumerator (point c s k l) (first c s k l (z 2)) (second c s k l (z 1) (z 3)) := by
    funext z
    rw [intrinsicSlice,BackgroundCurvature.intrinsic_eq_ambient]
    simp only [liftedFrame,liftFlat_spec,sphereBase_ambient]
  rw [he,contDiff_iff_contDiffAt]
  intro z
  have hframe := valid_frame h (latitude_unit (z 0)) (z 1) (z 2) (z 3)
  apply BackgroundCurvature.ambientNumerator_smooth (p := fun r : Normal => point c s (horizontal (r 0)) (height (r 0)))
    (x := fun r : Normal => first c s (horizontal (r 0)) (height (r 0)) (r 2))
    (y := fun r : Normal => second c s (horizontal (r 0)) (height (r 0)) (r 1) (r 3)) _ _ _ hframe.1 hframe.2.1
  all_goals
    first | unfold point | unfold first | unfold second
    apply ContDiffAt.prodMk
    all_goals
      apply contDiffAt_pi.mpr
      intro i
      fin_cases i <;> dsimp only [horizontal,height] <;> simp (config := { failIfUnchanged := false }) <;> fun_prop (disch := first | positivity | (intro x; positivity))

/-- The normal Hessian of the intrinsic curvature numerator is invertible at
every phase. This applies the strict quadratic estimate to the genuine
sphere-product curvature function. -/
theorem intrinsicSlice_normalHessian {c s : ℝ} (h : c^2+s^2=1) :
    (fderiv ℝ (fderiv ℝ (intrinsicSlice h)) 0).IsInvertible := by
  let u := fun q : ℝ × Normal => intrinsicSlice h q.2
  have hu : ContDiff ℝ ∞ u := (intrinsicSlice_smooth h).comp contDiff_snd
  have hh := curvature_hessian (u := u) hu 0 h (κ := 1/2) (by norm_num)
    (intrinsicSlice_zero h) (.of_forall fun z => by
      change _ ≤ intrinsicSlice h z
      linarith only [(intrinsicSlice_comparison h z).1])
  rwa [normalHessian_eq_slice hu 0 0] at hh

end Petersen.Background.LatitudeSlice
