import Petersen.LatitudeCurvature
import Petersen.BackgroundTimeRegularity

/-! # Intrinsic latitude slices and uniform positive normal Hessians at every time -/

noncomputable section
namespace Petersen.Background.LatitudeSlice
open Matrix Filter Topology
open scoped Matrix ContDiff

/-- A tangent vector whose inverse half-cometric realization is the given
round covector. Existence uses the actual tangent map of the sphere inclusion. -/
def liftCovector {t : ℝ} (_ht : 0<t) (p : Petersen.Total) (w : Background.Total)
    (hw : tangent (Cheeger.ambientPoint p) w) : E₄ :=
  ((Cheeger.ambientD_range p _).mpr ((tangent_cometric_iff _ w t).mpr hw)).choose

theorem liftCovector_spec {t : ℝ} (ht : 0<t) (p : Petersen.Total) (w : Background.Total)
    (hw : tangent (Cheeger.ambientPoint p) w) : BackgroundTime.flatVector ht p (liftCovector ht p w hw) = w := by
  let S := cometricEquiv (Cheeger.ambientPoint p) ht
  have he : Cheeger.ambientD p (liftCovector ht p w hw) = S w :=
    ((Cheeger.ambientD_range p _).mpr ((tangent_cometric_iff _ w t).mpr hw)).choose_spec
  exact (congrArg S.symm he).trans (S.symm_apply_apply w)

def timeFrame {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (z : Normal) : E₄ × E₄ :=
  let p := sphereBase h z
  let k := horizontal (z 0)
  let l := height (z 0)
  let hw := (valid_frame h (latitude_unit (z 0)) (z 1) (z 2) (z 3)).2.2
  (liftCovector ht p (first c s k l (z 2)) (sphereBase_ambient h z ▸ hw.1),
   liftCovector ht p (second c s k l (z 1) (z 3)) (sphereBase_ambient h z ▸ hw.2))

def intrinsicTimeSlice {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (z : Normal) :=
  curvatureNumerator (Cheeger.totalMetric ht) (sphereBase h z) (timeFrame ht h z).1 (timeFrame ht h z).2

theorem intrinsicTimeSlice_formula {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (z : Normal) :
    intrinsicTimeSlice ht h z =
      let k := horizontal (z 0)
      let l := height (z 0)
      BackgroundTime.ambientNumerator (1+t⁻¹) (point c s k l) (first c s k l (z 2)) (second c s k l (z 1) (z 3)) := by
  rw [intrinsicTimeSlice,BackgroundTime.intrinsic_eq_ambient_time]
  simp only [timeFrame,liftCovector_spec,sphereBase_ambient]

private theorem energy_scale (p x y : Background.Total) (t : ℝ) :
    min 1 (t^3)*bracketEnergy p x y (1/4) ≤ bracketEnergy p x y (t^3/4) := by
  let m := min 1 (t^3)
  let A := lengthSq (x.1 ⨯₃ y.1) + lengthSq (x.2 ⨯₃ y.2)
  let L := lengthSq (momentum p x ⨯₃ momentum p y)
  have hA : 0≤A := add_nonneg (lengthSq_nonneg _) (lengthSq_nonneg _)
  have hL : 0≤L := lengthSq_nonneg _
  have h₁ : m*A ≤ 1*A := mul_le_mul_of_nonneg_right (min_le_left _ _) hA
  have h₂ : m*L ≤ t^3*L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL
  change m*(A+(1/4)*L) ≤ A+t^3/4*L
  linarith only [h₁,h₂]

theorem intrinsicTimeSlice_comparison {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (z : Normal) :
    min 1 (t^3)*sliceEnergy c s z/2 ≤ intrinsicTimeSlice ht h z ∧
      (intrinsicTimeSlice ht h z=0 ↔ sliceEnergy c s z=0) := by
  have H := BackgroundTime.intrinsic_bracketEnergy ht (sphereBase h z) (timeFrame ht h z).1 (timeFrame ht h z).2
  dsimp only at H
  change _ ≤ intrinsicTimeSlice ht h z ∧ (intrinsicTimeSlice ht h z=0 ↔ _) at H
  simp only [timeFrame,liftCovector_spec,sphereBase_ambient] at H
  refine ⟨(div_le_div_of_nonneg_right (energy_scale _ _ _ t) (by norm_num)).trans H.1,?_⟩
  exact H.2.trans ((bracketEnergy_zero_iff _ _ _ (by positivity : 0<t^3/4)).trans
    (bracketEnergy_zero_iff _ _ _ (by norm_num : (0:ℝ)<1/4)).symm)

theorem intrinsicTimeSlice_zero {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) :
    intrinsicTimeSlice ht h 0 = 0 := (intrinsicTimeSlice_comparison ht h 0).2.mpr (sliceEnergy_zero h)

set_option linter.unusedSimpArgs false in
theorem intrinsicTimeSlice_smooth {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) :
    ContDiff ℝ ∞ (intrinsicTimeSlice ht h) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  simp_rw [show intrinsicTimeSlice ht h = _ from funext (intrinsicTimeSlice_formula ht h)]
  have hframe := valid_frame h (latitude_unit (z 0)) (z 1) (z 2) (z 3)
  apply BackgroundTime.ambientNumerator_smooth (a:=fun _ : Normal => 1+t⁻¹)
    (p:=fun r : Normal => point c s (horizontal (r 0)) (height (r 0)))
    (x:=fun r : Normal => first c s (horizontal (r 0)) (height (r 0)) (r 2))
    (y:=fun r : Normal => second c s (horizontal (r 0)) (height (r 0)) (r 1) (r 3))
    contDiffAt_const _ _ _ (by linarith [inv_pos.mpr ht]) hframe.1 hframe.2.1
  all_goals
    apply ContDiffAt.prodMk
    all_goals
      apply contDiffAt_pi.mpr
      intro i
      fin_cases i <;> simp [point,first,second,horizontal,height] <;> fun_prop (disch := first | positivity | (intro x; positivity))

/-- A lower bound for the bilinear Hessian on every vector at every longitude.
The same estimate applies at the diagonals. -/
theorem intrinsicTimeSlice_hessian_lower {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (v : Normal) :
    min 1 (t^3)*normalSize v/12 ≤ fderiv ℝ (fderiv ℝ (intrinsicTimeSlice ht h)) 0 v v := by
  let m := min 1 (t^3)
  have hm : 0≤m := le_min zero_le_one (by positivity)
  have hB := hessian_bound_on_line ((intrinsicTimeSlice_smooth ht h).contDiffAt.of_le (by decide))
    v (m*normalSize v/24)
  have hd : ∀ᶠ r : ℝ in 𝓝 0, |r*v 0| < 1 :=
    (continuous_abs.comp (continuous_id.mul (continuous_const (y:=v 0)))).continuousAt.eventually_lt
      continuousAt_const (by simp)
  apply le_trans _ (hB _)
  · dsimp [m]; linarith
  · filter_upwards [hd] with r hr
    have he := mul_le_mul_of_nonneg_left (sliceEnergy_coercive h (r • v) hr.le) hm
    have hc := (intrinsicTimeSlice_comparison ht h (r • v)).1
    have hN : normalSize (r • v) = r^2*normalSize v := by simp [normalSize]; ring
    rw [hN] at he
    rw [intrinsicTimeSlice_zero,sub_zero]
    change m*sliceEnergy c s (r • v)/2 ≤ _ at hc
    linarith only [he,hc]

/-- A uniform lower bound on the true normal Hessian throughout t ≥ 1/2. -/
theorem intrinsicTimeSlice_uniform {t c s : ℝ} (ht : 0<t) (hhalf : 1/2≤t) (h : c^2+s^2=1) (v : Normal) :
    normalSize v/96 ≤ fderiv ℝ (fderiv ℝ (intrinsicTimeSlice ht h)) 0 v v := by
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hhalf 3
  have hm : (1/8:ℝ) ≤ min 1 (t^3) := le_min (by norm_num) (by norm_num at hpow; linarith)
  have hN : 0≤normalSize v := by unfold normalSize; positivity
  linarith only [mul_le_mul_of_nonneg_right hm hN,intrinsicTimeSlice_hessian_lower ht h v]

theorem intrinsicTimeSlice_hessian_invertible {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) :
    (fderiv ℝ (fderiv ℝ (intrinsicTimeSlice ht h)) 0).IsInvertible := by
  let u := fun q : ℝ × Normal => intrinsicTimeSlice ht h q.2
  have hu : ContDiff ℝ ∞ u := (intrinsicTimeSlice_smooth ht h).comp contDiff_snd
  have hm : 0<min 1 (t^3)/2 := by positivity
  have hh := curvature_hessian (u:=u) hu 0 h hm (intrinsicTimeSlice_zero ht h) (.of_forall fun z => by
    change _ ≤ intrinsicTimeSlice ht h z
    linarith only [(intrinsicTimeSlice_comparison ht h z).1])
  rwa [normalHessian_eq_slice hu 0 0] at hh

end Petersen.Background.LatitudeSlice
