import Petersen.IntrinsicAxisCurvature
import Petersen.CertificateRiemannSeries
import Petersen.CheegerCurvature

/-! # Strict quadratic growth on the generic fixed-base graph slice -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open CheegerCurvature

private def graphBound (s c a b e f : ℝ) : ℝ :=
  (((2*e+a)/3)^2 + ((f+2*b)/3)^2 + (((-a-c*b+e+c*f)/3)^2 + (s*(f-b)/3)^2)/4)/2

/-- The two round-area terms and two horizontal Lie-bracket components give
a homogeneous positive-definite lower bound on the graph displacement. -/
def graphLower (c s : ℝ) (v : Vec) :=
  let D := 4-c*c
  graphBound s c ((2*v 0-c*v 1)/D) ((2*v 1-c*v 0)/D) ((2*v 2-c*v 3)/D) ((2*v 3-c*v 2)/D)

theorem graphLower_smul (c s t : ℝ) (v : Vec) :
    graphLower c s (t • v) = t^2 * graphLower c s v := by
  simp only [graphLower,graphBound,Pi.smul_apply,smul_eq_mul]
  ring

theorem graphLower_pos {c s z : ℝ} (h : GenericAngle c s z) {v : Vec} (hv : v ≠ 0) :
    0 < graphLower c s v := by
  let D := 4-c*c
  have hD : D ≠ 0 := by dsimp [D]; nlinarith only [h.cos_sq,h.pos]
  have hS : s ≠ 0 := by rintro rfl; nlinarith only [h.sin_sq,h.pos]
  let a := (2*v 0-c*v 1)/D
  let b := (2*v 1-c*v 0)/D
  let e := (2*v 2-c*v 3)/D
  let f := (2*v 3-c*v 2)/D
  change 0 < graphBound s c a b e f
  by_contra! hn
  unfold graphBound at hn
  have hA : 2*e+a=0 := by nlinarith [sq_nonneg (f+2*b),sq_nonneg (-a-c*b+e+c*f),sq_nonneg (s*(f-b)),sq_nonneg (2*e+a)]
  have hB : f+2*b=0 := by nlinarith [sq_nonneg (f+2*b),sq_nonneg (-a-c*b+e+c*f),sq_nonneg (s*(f-b)),sq_nonneg (2*e+a)]
  have hC : -a-c*b+e+c*f=0 := by nlinarith [sq_nonneg (f+2*b),sq_nonneg (-a-c*b+e+c*f),sq_nonneg (s*(f-b)),sq_nonneg (2*e+a)]
  have hE : s*(f-b)=0 := by nlinarith [sq_nonneg (f+2*b),sq_nonneg (-a-c*b+e+c*f),sq_nonneg (s*(f-b)),sq_nonneg (2*e+a)]
  have heq : f = b := sub_eq_zero.mp ((mul_eq_zero.mp hE).resolve_left hS)
  have hb : b=0 := by linarith only [heq,hB]
  have hf : f=0 := heq.trans hb
  rw [hf,hb] at hC
  have ha : a=0 := by linarith only [hC,hA]
  have he : e=0 := by linarith only [ha,hA]
  have clear (u w : ℝ) (hu : (2*u-c*w)/D=0) (hw : (2*w-c*u)/D=0) : u=0 := by
    have hu' := (div_eq_zero_iff.mp hu).resolve_right hD
    have hw' := (div_eq_zero_iff.mp hw).resolve_right hD
    apply (mul_eq_zero.mp (show D*u=0 by dsimp [D]; linear_combination 2*hu'+c*hw')).resolve_left hD
  apply hv
  funext i
  fin_cases i
  · exact clear _ _ ha hb
  · exact clear _ _ hb ha
  · exact clear _ _ he hf
  · exact clear _ _ hf he

theorem rayRiemann_initial {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    rayRiemann ax c s 0 i j k l = riemann c s i j k l := by
  simpa only [coeff_rayRiemannSeries,coeffAt_zero] using rayRiemann_coeff_zero h ax i j k l

theorem graph_background_lower {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (v : Vec) :
    graphLower c s v ≤ rayCurvature ax c s 0 ![1,v 0,0,v 1] ![0,v 2,1,v 3] := by
  have hc : c^2+s^2=1 := by linarith only [h.sin_sq,h.cos_sq]
  let x : Vec := ![1,v 0,0,v 1]
  let y : Vec := ![0,v 2,1,v 3]
  change _ ≤ rayCurvature ax c s 0 x y
  simp only [rayCurvature,rayRiemann_initial h]
  apply le_trans _ (chartNumerator_lower hc x y)
  let G := frameForms c s (flat c x) (flat c y)
  have hh : graphLower c s v =
      (G.first^2+G.second^2+(G.lie 0*G.lie 0 + G.lie 1*G.lie 1)/4)/2 := by
    simp [graphLower,graphBound,G,frameForms,flat,area,axisMomentum,cross3,x,y]
    ring
  rw [hh]
  change _ ≤ (G.first^2+G.second^2+dot3 G.lie G.lie/4)/2
  unfold dot3
  nlinarith only [sq_nonneg (G.lie 2)]

theorem graph_background_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    rayCurvature ax c s 0 ![1,0,0,0] ![0,0,1,0] = 0 := by
  have hc : c^2+s^2=1 := by linarith only [h.sin_sq,h.cos_sq]
  simp only [rayCurvature,rayRiemann_initial h]
  change chartNumerator c s _ _ = 0
  rw [chartNumerator_eq hc]
  simp [pairing,frameForms,flat,area,axisMomentum,cross3,CheegerCurvature.verticalPair,dot3,axisCorrection]

end Petersen.Certificate.BackgroundJets
