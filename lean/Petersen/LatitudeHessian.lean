import Petersen.LatitudeSlice
import Petersen.HessianBound

/-! # Uniformly positive normal Hessian in latitude coordinates

Stereographic latitude makes the slice smooth in all four real variables.
The result covers the diagonal and antidiagonal without a limiting argument.
-/

noncomputable section
open Filter Topology
open scoped ContDiff Matrix
namespace Petersen.Background.LatitudeSlice

abbrev Normal := Fin 4 → ℝ

def height (r : ℝ) : ℝ := 2*r/(1+r^2)
def horizontal (r : ℝ) : ℝ := (1-r^2)/(1+r^2)

theorem latitude_unit (r : ℝ) : horizontal r ^ 2 + height r ^ 2 = 1 := by
  have h : 1+r^2 ≠ 0 := by positivity
  simp only [horizontal,height]
  field_simp
  ring

def sliceEnergy (c s : ℝ) (z : Normal) : ℝ :=
  let k := horizontal (z 0)
  let l := height (z 0)
  bracketEnergy (point c s k l) (first c s k l (z 2)) (second c s k l (z 1) (z 3)) (1/4)

def normalSize (z : Normal) : ℝ := z 0^2 + z 1^2 + z 2^2 + z 3^2

theorem normalSize_pos {z : Normal} (hz : z ≠ 0) : 0 < normalSize z := by
  by_contra! hn
  apply hz
  ext i
  unfold normalSize at hn
  fin_cases i
  all_goals first | change z 0 = 0 | change z 1 = 0 | change z 2 = 0 | change z 3 = 0
  all_goals nlinarith only [hn,sq_nonneg (z 0),sq_nonneg (z 1),sq_nonneg (z 2),sq_nonneg (z 3)]

theorem sliceEnergy_smooth {c s : ℝ} (h : c^2+s^2=1) : ContDiff ℝ ∞ (sliceEnergy c s) := by
  have he : sliceEnergy c s = fun z : Normal =>
      z 1^2+z 2^2+((c*z 1+z 3-z 2*horizontal (z 0))^2+
      (s*z 1+height (z 0))^2*(1+z 2^2))/4 :=
    funext fun z => energy_formula h (latitude_unit (z 0)) _ _ _
  rw [he]
  unfold height horizontal
  fun_prop (disch := intro x; positivity)

theorem sliceEnergy_zero {c s : ℝ} (h : c^2+s^2=1) : sliceEnergy c s 0 = 0 := by
  unfold sliceEnergy
  rw [energy_formula h (latitude_unit _)]
  simp [height]

theorem sliceEnergy_coercive {c s : ℝ} (h : c^2+s^2=1) (z : Normal) (hz : |z 0| ≤ 1) :
    normalSize z ≤ 12 * sliceEnergy c s z := by
  have hsq : (z 0)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hh : (z 0)^2 ≤ height (z 0)^2 := by
    have hden : 0 < 1+(z 0)^2 := by positivity
    rw [height,div_pow,le_div_iff₀ (sq_pos_of_pos hden)]
    have h : (1+(z 0)^2)^2 ≤ 4 := by
      calc (1+(z 0)^2)^2 ≤ 2^2 := pow_le_pow_left₀ hden.le (by linarith only [hsq]) 2
           _ = 4 := by norm_num
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (z 0))]
  have hb := energy_controls_normal h (latitude_unit (z 0)) (z 1) (z 2) (z 3)
  change _ ≤ 12*sliceEnergy c s z at hb
  unfold normalSize
  linarith only [hh,hb]

/-- Any smooth curvature numerator on the slice which dominates the
bracket energy has invertible normal Hessian if it vanishes at the origin. -/
theorem curvature_hessian {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {u : P × Normal → ℝ} (hu : ContDiff ℝ ∞ u) (p : P) {c s κ : ℝ}
    (h : c^2+s^2=1) (hκ : 0 < κ) (h₀ : u (p,0) = 0)
    (hbound : ∀ᶠ z in 𝓝 (0 : Normal), κ * sliceEnergy c s z ≤ u (p,z)) :
    (normalHessian u (p,0)).IsInvertible := by
  apply normalHessian_invertible_of_growth hu p
  intro v hv
  refine ⟨κ*normalSize v/12,by have := normalSize_pos hv; positivity,?_⟩
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.smul (continuous_const (y := v))).tendsto (0:ℝ)
  have hc : ∀ᶠ t : ℝ in 𝓝 0, |t*v 0| < 1 := by
    simpa only [zero_mul,abs_zero] using
      ((continuous_abs.comp (continuous_id.mul (continuous_const (y := v 0)))).continuousAt (x := (0:ℝ))).eventually_lt
        (continuousAt_const (y := (1:ℝ))) (by simp)
  filter_upwards [ht hbound,hc] with t hB hh
  have hE := sliceEnergy_coercive h (t • v) hh.le
  have he : normalSize (t • v) = t^2*normalSize v := by simp [normalSize]; ring
  rw [he] at hE
  rw [h₀,sub_zero]
  change κ * sliceEnergy c s (t • v) ≤ u (p,t • v) at hB
  linarith only [mul_le_mul_of_nonneg_left hE hκ.le,hB]

theorem sliceEnergy_hessian {c s : ℝ} (h : c^2+s^2=1) :
    (fderiv ℝ (fderiv ℝ (sliceEnergy c s)) 0).IsInvertible := by
  let u := fun q : ℝ × Normal => sliceEnergy c s q.2
  have hu : ContDiff ℝ ∞ u := (sliceEnergy_smooth h).comp contDiff_snd
  have hh := curvature_hessian (u := u) hu 0 h (κ := 1) zero_lt_one
    (sliceEnergy_zero h) (.of_forall fun z => by simp [u])
  rwa [normalHessian_eq_slice hu 0 0] at hh

end Petersen.Background.LatitudeSlice
