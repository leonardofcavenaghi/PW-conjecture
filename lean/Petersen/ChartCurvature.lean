import Petersen.FlatCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Curvature under a coordinate change tangent to the identity

The normalized and stereographic sphere coordinates have identical linear
and quadratic jets. The third derivatives of their transition enter the
second metric derivatives, then cancel from the curvature numerator.
-/

noncomputable section
open scoped ContDiff
namespace Petersen.ChartCurvature

open FlatCoordinates
variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def d (v : E₄) (f : E₄ → W) (x : E₄) : W := fderiv ℝ f x v

@[fun_prop] theorem smooth_d {v : E₄} {f : E₄ → W} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (d v f) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem d_apply {A : E₄ → W →L[ℝ] Y} {b : E₄ → W}
    (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b) (v x : E₄) :
    d v (fun y => A y (b y)) x = A x (d v b x) + d v A x (b x) := by
  simp only [d, fderiv_clm_apply (hA.differentiable (by simp) x) (hb.differentiable (by simp) x),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]

theorem d_apply_const {A : E₄ → W →L[ℝ] Y} (hA : ContDiff ℝ ∞ A) (v x : E₄) (b : W) :
    d v (fun y => A y b) x = d v A x b := by
  simpa [d] using d_apply (b := fun _ => b) hA contDiff_const v x

private theorem d_add {f g : E₄ → W} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v x : E₄) :
    d v (fun y => f y + g y) x = d v f x + d v g x := by
  simp [d, fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]

theorem dd_apply {A : E₄ → W →L[ℝ] Y} {b : E₄ → W}
    (hA : ContDiff ℝ ∞ A) (hb : ContDiff ℝ ∞ b) (v w x : E₄) :
    d v (d w (fun y => A y (b y))) x =
      A x (d v (d w b) x) + d v A x (d w b x) +
      (d w A x (d v b x) + d v (d w A) x (b x)) := by
  simp_rw [funext (d_apply hA hb w)]
  rw [d_add (hA.clm_apply (smooth_d hb)) ((smooth_d hA).clm_apply hb),
    d_apply hA (smooth_d hb), d_apply (smooth_d hA) hb]

/-- Pullback of a metric field in ordinary coordinates. -/
def pull (F : E₄ → E₄) (G : MetricField) : ChartTensor := fun x a b =>
  G (F x) (fderiv ℝ F x a) (fderiv ℝ F x b)

theorem d_comp {F : E₄ → E₄} {g : E₄ → W} (hF : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ g)
    (v x : E₄) : d v (g ∘ F) x = fderiv ℝ g (F x) (d v F x) :=
  congrArg (· v) (fderiv_comp x (hg.differentiable (by simp) _) (hF.differentiable (by simp) x))

theorem dd_eq {f : E₄ → W} (hf : ContDiff ℝ ∞ f) (v w x : E₄) :
    d v (d w f) x = fderiv ℝ (fderiv ℝ f) x v w :=
  d_apply_const (hf.fderiv_right (m := ∞) (by simp)) v x w

theorem dd_symm {f : E₄ → W} (hf : ContDiff ℝ ∞ f) (v w x : E₄) :
    d v (d w f) x = d w (d v f) x := by
  rw [dd_eq hf, dd_eq hf]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp; decide) _ _

private theorem dd_comp_center {F : E₄ → E₄} {g : E₄ → W} (hF : ContDiff ℝ ∞ F)
    (hg : ContDiff ℝ ∞ g) (h₀ : F 0 = 0) (h₁ : fderiv ℝ F 0 = ContinuousLinearMap.id ℝ E₄)
    (h₂ : fderiv ℝ (fderiv ℝ F) 0 = 0) (v w : E₄) :
    d v (d w (g ∘ F)) 0 = d v (d w g) 0 := by
  rw [funext (d_comp hF hg w)]
  let A := fderiv ℝ g ∘ F
  change d v (fun x => A x (d w F x)) 0 = _
  have hA := (hg.fderiv_right (m := ∞) (by simp)).comp hF
  rw [d_apply hA (smooth_d hF), dd_eq hF, show d v A 0 = _ from d_comp hF
    (hg.fderiv_right (m := ∞) (by simp)) v 0, dd_eq hg]
  simp [d, h₀,h₁,h₂]

private theorem component_derivatives {F : E₄ → E₄} {G : MetricField}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (h₀ : F 0 = 0)
    (h₁ : fderiv ℝ F 0 = ContinuousLinearMap.id ℝ E₄)
    (h₂ : fderiv ℝ (fderiv ℝ F) 0 = 0) (v w a b : E₄) :
    let g := fun x => G x a b
    let f := fun x => pull F G x a b
    d w f 0 = d w g 0 ∧
      d v (d w f) 0 = d v (d w g) 0 + G 0 (d v (d w (d a F)) 0) b +
        G 0 a (d v (d w (d b F)) 0) := by
  let A := G ∘ F
  let B := fun x => A x (d a F x)
  have hA : ContDiff ℝ ∞ A := hG.comp hF
  have hB : ContDiff ℝ ∞ B := hA.clm_apply (smooth_d hF)
  have hz (r : E₄) : d r F 0 = r := by simp [d,h₁]
  have hzz (r s : E₄) : d r (d s F) 0 = 0 := by simp [dd_eq hF,h₂]
  have hinit : A 0 = G 0 := by simp [A,h₀]
  have hDA (r : E₄) : d r A 0 = d r G 0 := by
    rw [show d r A 0 = _ from d_comp hF hG r 0, h₀,hz]
    rfl
  dsimp only
  change d w (fun x => B x (d b F x)) 0 = _ ∧ d v (d w (fun x => B x (d b F x))) 0 = _
  constructor
  · rw [d_apply hB (smooth_d hF), hzz,hz,map_zero,zero_add,show d w B 0 = _ from d_apply hA (smooth_d hF) w 0]
    simp [hzz,hz,hDA,d_apply_const (hG.clm_apply contDiff_const),d_apply_const hG]
  · rw [dd_apply hB (smooth_d hF),hzz,hzz,hz,show d v (d w B) 0 = _ from dd_apply hA (smooth_d hF) v w 0]
    have hc : d v (d w A) 0 = d v (d w G) 0 := dd_comp_center hF hG h₀ h₁ h₂ v w
    have hconst : d v (d w (fun x => G x a b)) 0 = d v (d w G) 0 a b := by
      simp_rw [funext (fun x => d_apply_const (hG.clm_apply (contDiff_const (c := a))) w x b)]
      simp_rw [funext (fun x => d_apply_const hG w x a)]
      rw [d_apply_const ((smooth_d hG).clm_apply contDiff_const),d_apply_const (smooth_d hG)]
    simp [hconst,B,hzz,hz,hinit,hc]
    ring

/-- The scalar numerator is invariant under chart transitions with identical
value, first derivative, and second derivative to the identity at the origin. -/
theorem curvature_pull {F : E₄ → E₄} {G : MetricField}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (h₀ : F 0 = 0)
    (h₁ : fderiv ℝ F 0 = ContinuousLinearMap.id ℝ E₄)
    (h₂ : fderiv ℝ (fderiv ℝ F) 0 = 0) (hsym : ∀ a b, G 0 a b = G 0 b a) (X Y : E₄) :
    coordinateCurvature (pull F G) 0 X Y = coordinateCurvature (tensor G) 0 X Y := by
  have h := component_derivatives hF hG h₀ h₁ h₂
  have hΓ (a b c : E₄) : christoffel (pull F G) 0 a b c = christoffel (tensor G) 0 a b c := by
    unfold christoffel
    exact congrArg (· / 2) (congrArg₂ (·-·) (congrArg₂ (·+·) (h a a b c).1 (h b b a c).1) (h c c a b).1)
  have hM : metricMatrix (pull F G) 0 = metricMatrix (tensor G) 0 := by ext i j; simp [pull,metricMatrix,tensor,h₀,h₁]
  unfold coordinateCurvature
  simp only [hM,hΓ]
  congr 1
  unfold principalCurvature
  change d X (d Y _) 0 - (d X (d X _) 0 + d Y (d Y _) 0)/2 = _
  rw [(h X Y X Y).2,(h X X Y Y).2,(h Y Y X X).2]
  have ha : d X (d Y (d X F)) 0 = d X (d X (d Y F)) 0 := by rw [funext fun z => dd_symm hF Y X z]
  have hb : d X (d Y (d Y F)) 0 = d Y (d Y (d X F)) 0 := by
    rw [dd_symm (smooth_d hF) X Y, funext fun z => dd_symm hF X Y z]
  rw [ha,hb,hsym Y (d X (d X (d Y F)) 0),hsym X (d Y (d Y (d X F)) 0)]
  dsimp only [tensor,direction,d]
  ring_nf
  rfl

end Petersen.ChartCurvature
