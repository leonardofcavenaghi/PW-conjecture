import Petersen.TiltedPhysicalJets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Local angle and tilt coordinates on the physical flat flags -/

noncomputable section
open Matrix Filter Topology Set
open scoped Matrix ContDiff
namespace Petersen.MixedHalfTurn
open Real hiding Angle
open Background Perturbation AngularChart AngularVariation
local notation "Frame" => Background.LatitudeSlice.Axes

/-- The longitude lift about θ selects the nearby branch of the circle angle. -/
def phaseInverse (θ x y : ℝ) := θ+arcsin (cos θ*y-sin θ*x)

theorem phaseInverse_center (θ : ℝ) : phaseInverse θ (cos θ) (sin θ)=θ := by
  simp [phaseInverse,mul_comm]

theorem phaseInverse_pair (θ : ℝ) {x y : ℝ} (hu : x^2+y^2=1)
    (hpos : 0<cos θ*x+sin θ*y) :
    cos (phaseInverse θ x y)=x ∧ sin (phaseInverse θ x y)=y := by
  let C := cos θ*x+sin θ*y
  let S := cos θ*y-sin θ*x
  have hcs : C^2+S^2=1 := by
    dsimp [C,S]
    linear_combination (x^2+y^2)*(cos_sq_add_sin_sq θ)+hu
  have hsin : sin (arcsin S)=S :=
    sin_arcsin (by nlinarith [sq_nonneg C]) (by nlinarith [sq_nonneg C])
  have hcos : cos (arcsin S)=C := by
    have htr := sin_sq_add_cos_sq (arcsin S)
    rw [hsin] at htr
    nlinarith only [htr,hcs,cos_arcsin_nonneg S,(show 0<C from hpos)]
  change cos (θ+arcsin S)=x ∧ sin (θ+arcsin S)=y
  rw [cos_add,sin_add,hsin,hcos]
  dsimp [C,S]
  constructor
  · linear_combination x*(cos_sq_add_sin_sq θ)
  · linear_combination y*(cos_sq_add_sin_sq θ)

/-- Inverse tilt angles of a unit axis on the open northern hemisphere. -/
def tiltInverse (b : Vec) : Angle := (arcsin (b 0/cos (arcsin (b 1))),arcsin (b 1))

@[simp] theorem tiltInverse_north : tiltInverse ez=0 := by simp [tiltInverse,ez]

theorem tiltInverse_cont : ContinuousAt tiltInverse ez := by
  have hy : ContinuousAt (fun b : Vec => arcsin (b 1)) ez := continuous_arcsin.continuousAt.comp (continuous_apply _).continuousAt
  have hc : ContinuousAt (fun b : Vec => cos (arcsin (b 1))) ez := continuous_cos.continuousAt.comp hy
  have hx := (continuous_apply (0:Fin 3)).continuousAt.div hc (by simp [ez])
  exact (continuous_arcsin.continuousAt.comp hx).prodMk hy

theorem tiltInverse_axis_nonneg {b : Vec} (hu : lengthSq b=1) (hz : 0≤b 2) :
    axis (tiltInverse b)=b := by
  let x := b 0
  let y := b 1
  let z := b 2
  let β := arcsin y
  have hyp : x^2+y^2+z^2=1 := by simpa [lengthSq,Matrix.vec3_dotProduct,pow_two,x,y,z] using hu
  have hy : sin β=y := sin_arcsin (by nlinarith [sq_nonneg x,sq_nonneg z]) (by nlinarith [sq_nonneg x,sq_nonneg z])
  have hc : (cos β)^2=x^2+z^2 := by have ht := sin_sq_add_cos_sq β; rw [hy] at ht; linarith
  by_cases hc₀ : cos β=0
  · have hx₀ : x=0 := by rw [hc₀] at hc; nlinarith only [hc,sq_nonneg z]
    have hz₀ : z=0 := by rw [hc₀] at hc; nlinarith only [hc,sq_nonneg x]
    ext i; fin_cases i
    · change sin (arcsin (x/cos β))*cos β=x; rw [hc₀,hx₀,mul_zero]
    · exact hy
    · change cos (arcsin (x/cos β))*cos β=z; rw [hc₀,hz₀,mul_zero]
  have hcpos : 0<cos β := lt_of_le_of_ne (cos_arcsin_nonneg y) (Ne.symm hc₀)
  have hxmin : -(cos β)≤x := by nlinarith [sq_nonneg z]
  have hxmax : x≤cos β := by nlinarith [sq_nonneg z]
  let α := arcsin (x/cos β)
  have hx : sin α=x/cos β := sin_arcsin ((le_div_iff₀ hcpos).mpr (by linarith)) ((div_le_iff₀ hcpos).mpr (by linarith))
  have hx' : sin α * cos β=x := (eq_div_iff hcpos.ne').mp hx
  have hn : (cos α*cos β)^2=z^2 := by
    have hunit := congrArg (fun r : ℝ => r*(cos β)^2) (sin_sq_add_cos_sq α)
    nlinarith only [hc,congrArg (·^2) hx',hunit] 
  have hh : cos α*cos β=z := by nlinarith only [hn,mul_nonneg (show 0≤cos α from cos_arcsin_nonneg (x/cos β)) hcpos.le,(show 0≤z from hz)]
  ext i; fin_cases i
  · exact hx'
  · exact hy
  · exact hh

theorem tiltInverse_axis {b : Vec} (hu : lengthSq b=1) (hz : 0<b 2) :
    axis (tiltInverse b)=b := tiltInverse_axis_nonneg hu hz.le

/-- The inverse tilt has bounded first derivative near the north pole. -/
theorem tiltInverse_smoothAt : ContDiffAt ℝ ∞ tiltInverse ez := by
  have hs (i : Fin 3) : ContDiffAt ℝ ∞ (fun b : Vec => b i) ez := by fun_prop
  have hy : ContDiffAt ℝ ∞ (fun b : Vec => arcsin (b 1)) ez :=
    (contDiffAt_arcsin (x:=ez 1) (by norm_num [ez]) (by norm_num [ez])).comp (g:=arcsin) (f:=fun b : Vec => b 1) ez (hs 1)
  have hx : ContDiffAt ℝ ∞ (fun b : Vec => b 0 / cos (arcsin (b 1))) ez :=
    (hs 0).div (Real.contDiff_cos.contDiffAt.comp ez hy) (by norm_num [ez])
  exact ((contDiffAt_arcsin (x:=ez 0 / cos (arcsin (ez 1))) (by norm_num [ez]) (by norm_num [ez])).comp (g:=arcsin) (f:=fun b : Vec => b 0 / cos (arcsin (b 1))) ez hx).prodMk hy

theorem north_distance_bound {b : Vec} (hu : lengthSq b=1) (hz : 0≤b 2) :
    ‖b-ez‖^2≤(b 0)^2+(b 1)^2 := by
  let R := (b 0)^2+(b 1)^2
  have hR : 0≤R := by dsimp [R]; positivity
  have hunit : (b 0)^2+(b 1)^2+(b 2)^2=1 := by simpa [lengthSq,Matrix.vec3_dotProduct,pow_two] using hu
  have hle : b 2≤1 := by nlinarith [sq_nonneg (b 0),sq_nonneg (b 1)]
  have hnorm : ‖b-ez‖≤√R := by
    apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) hR).mpr
    rw [sq_abs]
    fin_cases i
    · change (b 0-0)^2≤R; dsimp [R]; nlinarith only [sq_nonneg (b 1)]
    · change (b 1-0)^2≤R; dsimp [R]; nlinarith only [sq_nonneg (b 0)]
    · change (b 2-1)^2≤R; dsimp [R]; nlinarith only [hunit,mul_nonneg hz (sub_nonneg.mpr hle)]
  nlinarith only [sq_sqrt hR,sq_le_sq' ((neg_nonpos.mpr (sqrt_nonneg R)).trans (norm_nonneg _)) hnorm]

/-- The squared inverse tilt coordinates are uniformly bounded by the
two transverse squared components of every nearby unit normal. -/
theorem tiltInverse_bound : ∃ C : ℝ, 0≤C ∧ ∀ᶠ b in 𝓝 ez, lengthSq b=1 →
    ‖tiltInverse b‖^2≤C*((b 0)^2+(b 1)^2) := by
  obtain ⟨L,U,hU,hL⟩ := (tiltInverse_smoothAt.of_le (show (1:ℕ∞ω)≤∞ by decide)).exists_lipschitzOnWith
  refine ⟨(L:ℝ)^2,sq_nonneg _,?_⟩
  have hz : ∀ᶠ b : Vec in 𝓝 ez,0<b 2 :=
    (continuous_apply (2:Fin 3)).continuousAt (lt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hU,hz] with b hb hz hu
  have hh := hL.dist_le_mul b hb ez (mem_of_mem_nhds hU)
  rw [dist_eq_norm,dist_eq_norm,tiltInverse_north,sub_zero] at hh
  calc
    ‖tiltInverse b‖^2 ≤ ((L:ℝ)*‖b-ez‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
    _ ≤ _ := by rw [mul_pow]; gcongr; exact north_distance_bound hu hz.le

theorem tiltInverse_norm_le (b : Vec) : ‖tiltInverse b‖ ≤ π/2 := by
  have hh (x : ℝ) : |arcsin x|≤π/2 := abs_le.mpr (arcsin_mem_Icc x)
  exact max_le (hh _) (hh _)

/-- On the entire closed northern hemisphere, a single bound controls the
squared tilt parameters by the geometric function ρ. -/
theorem tiltInverse_bound_north : ∃ C : ℝ, 0≤C ∧ ∀ b : Vec, lengthSq b=1 → 0≤b 2 →
    ‖tiltInverse b‖^2≤C*((b 0)^2+(b 1)^2) := by
  obtain ⟨C,hC,hU⟩ := tiltInverse_bound
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp hU
  let A := (π/2)^2/r^2
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨max C A,hC.trans (le_max_left ..),fun b hu hz => ?_⟩
  let ρ := (b 0)^2+(b 1)^2
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  by_cases hb : b∈Metric.ball ez r
  · exact (hU hb hu).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hρ)
  · have hrb : r≤‖b-ez‖ := le_of_not_gt (by simpa only [Metric.mem_ball,dist_eq_norm] using hb)
    have hlarge : r^2≤ρ := (pow_le_pow_left₀ hr.le hrb 2).trans (north_distance_bound hu hz)
    have hq := pow_le_pow_left₀ (norm_nonneg _) (tiltInverse_norm_le b) 2
    have hAr : A*r^2=(π/2)^2 := by dsimp [A]; field_simp [hr.ne']
    calc
      _ ≤ (π/2)^2 := hq
      _ = A*r^2 := hAr.symm
      _ ≤ A*ρ := mul_le_mul_of_nonneg_left hlarge hA
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) hρ

end Petersen.MixedHalfTurn
