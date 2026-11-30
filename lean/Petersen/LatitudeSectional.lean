import Petersen.LatitudePlaneCoverage

/-! # Uniform normal Hessian bound for area-normalized sectional curvature -/

noncomputable section
namespace Petersen.Background.LatitudeSlice
open Filter Topology Matrix
open scoped Matrix ContDiff

private theorem timeFrame_independent {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (z : Normal) :
    LinearIndependent ℝ ![(timeFrame ht h z).1,(timeFrame ht h z).2] := by
  let p := sphereBase h z
  let k := horizontal (z 0)
  let l := height (z 0)
  let D : E₄ →ₗ[ℝ] Total := (cometricEquiv (Cheeger.ambientPoint p) ht).symm.toLinearMap.comp (Cheeger.ambientD p).toLinearMap
  have hu : D (timeFrame ht h z).1 = first c s k l (z 2) := by
    change BackgroundTime.flatVector ht p _ = _
    simp only [p,timeFrame,liftCovector_spec,k,l]
  have hv : D (timeFrame ht h z).2 = second c s k l (z 1) (z 3) := by
    change BackgroundTime.flatVector ht p _ = _
    simp only [p,timeFrame,liftCovector_spec,k,l]
  have hazi : ((second c s k l (z 1) (z 3)).2) ⬝ᵥ ![-s,c,0]=1 := by
    simp [second]
    nlinarith only [h]
  apply linearIndependent_fin2.mpr
  constructor
  · intro he
    change (timeFrame ht h z).2 = 0 at he
    have hz : second c s k l (z 1) (z 3)=0 := by rw [← hv,he,map_zero]
    rw [hz] at hazi; norm_num at hazi
  · intro a he
    change a • (timeFrame ht h z).2 = (timeFrame ht h z).1 at he
    have h₁ := congrArg D he
    rw [map_smul,hu,hv] at h₁
    have hbad := congrArg (fun q : Total => q.1 1) h₁
    norm_num [first,second] at hbad

def timePlane {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (z : Normal) : PlaneFrame :=
  ⟨sphereBase h z,(timeFrame ht h z).1,(timeFrame ht h z).2,timeFrame_independent ht h z⟩

def timeSec {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (z : Normal) :=
  sectional (Cheeger.totalMetric ht) (timePlane ht h z)

private def covGram (t : ℝ) (p x y : Total) : ℝ := (round x y + t*(momentum p x ⬝ᵥ momentum p y))/2

private theorem gram_actual {t : ℝ} (ht : 0<t) (p : Petersen.Total) (X Y : E₄) :
    (Cheeger.totalMetric ht).inner p X Y =
      covGram t (Cheeger.ambientPoint p) (BackgroundTime.flatVector ht p X) (BackgroundTime.flatVector ht p Y) := by
  rw [Cheeger.totalMetric_inner]
  let P := Cheeger.ambientPoint p
  let S := cometricEquiv P ht
  let U := BackgroundTime.flatVector ht p X
  let V := BackgroundTime.flatVector ht p Y
  change round U (Cheeger.ambientD p Y)/2 = (round U V+t*(momentum P U ⬝ᵥ momentum P V))/2
  rw [← cometric_pair]
  exact congrArg (fun w => round U w/2) (S.apply_symm_apply _).symm

private def sliceArea (t c s : ℝ) (z : Normal) : ℝ :=
  let k := horizontal (z 0)
  let l := height (z 0)
  let G := covGram t (point c s k l)
  let U := first c s k l (z 2)
  let V := second c s k l (z 1) (z 3)
  G U U * G V V - (G U V)^2

private theorem area_eq {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (z : Normal) :
    areaSq (Cheeger.totalMetric ht) (timePlane ht h z) = sliceArea t c s z := by
  unfold areaSq
  rw [gram_actual ht,gram_actual ht,gram_actual ht]
  simp only [timePlane,timeFrame,liftCovector_spec,sphereBase_ambient,sliceArea]

theorem timeSec_eq {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (z : Normal) :
    timeSec ht h z = intrinsicTimeSlice ht h z / sliceArea t c s z := by
  rw [timeSec,sectional,area_eq]; rfl

private theorem area_zero {t c s : ℝ} (h : c^2+s^2=1) : sliceArea t c s 0 = (1+2*t)/4 := by
  simp [sliceArea,covGram,round,momentum,point,first,second,horizontal,height,cross_apply]
  grind only

private theorem area_smooth (t c s : ℝ) : ContDiff ℝ ∞ (sliceArea t c s) := by
  unfold sliceArea
  simp [covGram,round,momentum,point,first,second,horizontal,height,cross_apply,Matrix.vecHead,Matrix.vecTail]
  fun_prop (disch := first | positivity | (intro x; positivity))

theorem timeSec_smooth {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) : ContDiff ℝ ∞ (timeSec ht h) := by
  rw [show timeSec ht h = _ from funext (timeSec_eq ht h)]
  exact (intrinsicTimeSlice_smooth ht h).div (area_smooth t c s)
    (fun z => by rw [← area_eq ht h]; exact (areaSq_pos _ _).ne')

/-- The true sectional curvature obeys the same strict Hessian estimate up
to the explicitly bounded Gram determinant of the moving frame. -/
theorem timeSec_hessian_lower {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (v : Normal) :
    min 1 (t^3)*normalSize v/(6*(1+2*t)) ≤ fderiv ℝ (fderiv ℝ (timeSec ht h)) 0 v v := by
  let m := min 1 (t^3)
  let B := (1+2*t)/2
  have hB : 0<B := by dsimp [B]; positivity
  have hm : 0≤m := le_min zero_le_one (by positivity)
  have hN : 0≤normalSize v := by unfold normalSize; positivity
  let C := m*normalSize v/(24*B)
  have hC : 0≤C := by dsimp [C]; positivity
  have hess := hessian_bound_on_line ((timeSec_smooth ht h).contDiffAt.of_le (by decide)) v C
  apply le_trans _ (hess _)
  · change _ ≤ 2*(m*normalSize v/(24*((1+2*t)/2)))
    dsimp [m]; apply le_of_eq; field_simp; ring
  · have htend : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.smul (continuous_const (y:=v))).tendsto (0:ℝ)
    have hA : ∀ᶠ z in 𝓝 (0:Normal), sliceArea t c s z < B :=
      (area_smooth t c s).continuous.continuousAt.eventually_lt continuousAt_const (by rw [area_zero h]; dsimp [B]; linarith)
    have hd : ∀ᶠ r : ℝ in 𝓝 0, |r*v 0|<1 :=
      (continuous_abs.comp (continuous_id.mul (continuous_const (y:=v 0)))).continuousAt.eventually_lt
        continuousAt_const (by simp)
    filter_upwards [htend hA,hd] with r harea hr
    rw [timeSec_eq,timeSec_eq,intrinsicTimeSlice_zero,zero_div,sub_zero]
    have hapos : 0<sliceArea t c s (r • v) := by rw [← area_eq ht h]; exact areaSq_pos _ _
    apply (le_div_iff₀ hapos).mpr
    apply le_trans (mul_le_mul_of_nonneg_left harea.le (mul_nonneg hC (sq_nonneg r)))
    have hc := (intrinsicTimeSlice_comparison ht h (r • v)).1
    have he := mul_le_mul_of_nonneg_left (sliceEnergy_coercive h (r • v) hr.le) hm
    have hn : normalSize (r • v) = r^2*normalSize v := by simp [normalSize]; ring
    rw [hn] at he
    have heq : C*r^2*B = m*normalSize v*r^2/24 := by dsimp [C]; field_simp
    rw [heq]
    change m*sliceEnergy c s (r • v)/2 ≤ _ at hc
    linarith only [he,hc]

/-- Phase-independent positive lower bound for the sectional Hessian on an
interval containing the time used in the deformation. -/
theorem timeSec_hessian_uniform {t c s : ℝ} (ht : 0<t) (hl : 1/2≤t) (hu : t≤2) (h : c^2+s^2=1) (v : Normal) :
    normalSize v/240 ≤ fderiv ℝ (fderiv ℝ (timeSec ht h)) 0 v v := by
  apply le_trans _ (timeSec_hessian_lower ht h v)
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hl 3
  have hm : (1/8:ℝ) ≤ min 1 (t^3) := le_min (by norm_num) (by norm_num at hpow; linarith)
  have hN : 0≤normalSize v := by unfold normalSize; positivity
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hm hN,mul_le_mul_of_nonneg_right hu hN]

end Petersen.Background.LatitudeSlice
