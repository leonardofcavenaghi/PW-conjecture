import Petersen.LinearCoordinates
import Petersen.GaugeComparisonPlane

/-! # Metric jets under nonlinear coordinate changes -/

noncomputable section
open scoped ContDiff
namespace Petersen.ChartCurvature
open FlatCoordinates

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem dd_comp {F : E₄ → E₄} {g : E₄ → W} (hF : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ g)
    (v w x : E₄) : d v (d w (g ∘ F)) x =
      d (d v F x) (d (d w F x) g) (F x) + d (d v (d w F) x) g (F x) := by
  rw [funext (d_comp hF hg w)]
  let A := fderiv ℝ g ∘ F
  change d v (fun y => A y (d w F y)) x = _
  rw [d_apply ((hg.fderiv_right (m := ∞) (by simp)).comp hF) (smooth_d hF),
    show d v A x = _ from d_comp hF (hg.fderiv_right (m := ∞) (by simp)) v x, dd_eq hg]
  exact add_comm _ _

theorem component_change {F : E₄ → E₄} {G : MetricField}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (x v w a b : E₄) :
    let J := fun k => d k F x
    let S := fun k l => d k (d l F) x
    let C := fun k l m => d k (d l (d m F)) x
    let g := G (F x)
    let P := fun k l m => d k G (F x) l m
    let Q := fun k l m n => d k (d l G) (F x) m n
    d w (fun y => pull F G y a b) x = P (J w) (J a) (J b) + g (S w a) (J b) + g (J a) (S w b) ∧
    d v (d w (fun y => pull F G y a b)) x =
      Q (J v) (J w) (J a) (J b) + P (S v w) (J a) (J b) +
      P (J v) (S w a) (J b) + P (J v) (J a) (S w b) +
      P (J w) (S v a) (J b) + P (J w) (J a) (S v b) +
      g (S v a) (S w b) + g (S w a) (S v b) +
      g (C v w a) (J b) + g (J a) (C v w b) := by
  let A := G ∘ F
  let B := fun y => A y (d a F y)
  have hA := hG.comp hF
  have hB : ContDiff ℝ ∞ B := hA.clm_apply (smooth_d hF)
  have hB₁ (k : E₄) := d_apply hA (smooth_d (v:=a) hF) k x
  have hB₂ := dd_apply hA (smooth_d (v:=a) hF) v w x
  have hA₁ (k : E₄) : d k (G ∘ F) x = d (d k F x) G (F x) := d_comp hF hG k x
  dsimp only
  change d w (fun y => B y (d b F y)) x = _ ∧ d v (d w (fun y => B y (d b F y))) x = _
  constructor
  · rw [d_apply hB (smooth_d hF)]
    dsimp only [B,A]
    rw [hB₁,hA₁]
    simp [ContinuousLinearMap.add_apply,Function.comp_apply]; ring
  · rw [dd_apply hB (smooth_d hF)]
    dsimp only [B,A]
    rw [hB₁,hB₁,hB₂,dd_comp hF hG]
    simp only [hA₁,ContinuousLinearMap.add_apply,Function.comp_apply]
    ring

private theorem d_symm {G : MetricField} (hg : ∀ x a b, G x a b = G x b a)
    (hG : ContDiff ℝ ∞ G) (x k a b : E₄) : d k G x a b = d k G x b a := by
  have he : (fun y => G y a b) = fun y => G y b a := funext fun y => hg y a b
  change fderiv ℝ G x k a b = fderiv ℝ G x k b a
  rw [← GaugeComparison.direction_entry hG,←GaugeComparison.direction_entry hG,he]

theorem christoffel_change {F : E₄ → E₄} {G : MetricField}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hsym : ∀ x a b, G x a b = G x b a) (x a b c : E₄) :
    christoffel (pull F G) x a b c =
      christoffel (tensor G) (F x) (d a F x) (d b F x) (d c F x) +
        G (F x) (d a (d b F) x) (d c F x) := by
  let P := fun u v w => d u G (F x) v w
  have T (a b c : E₄) : direction a (fun y => tensor G y b c) (F x) = P a b c :=
    GaugeComparison.direction_entry hG _ _ _ _
  have h (a b c : E₄) := (component_change hF hG x a a b c).1
  unfold christoffel
  simp only [T]
  change (d a _ x + d b _ x - d c _ x)/2 = _
  rw [h,h,h]
  simp only [P,dd_symm hF,hsym (F x)]
  ring

theorem principal_change {F : E₄ → E₄} {G : MetricField}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hsym : ∀ x a b, G x a b = G x b a) (x a b : E₄) :
    let J := fun k => d k F x
    let S := fun k l => d k (d l F) x
    let Γ := christoffel (tensor G) (F x)
    let g := G (F x)
    principalCurvature (pull F G) x a b =
      principalCurvature (tensor G) (F x) (J a) (J b) +
      Γ (J a) (J a) (S b b) + Γ (J b) (J b) (S a a) - 2*Γ (J a) (J b) (S a b) +
      g (S a a) (S b b) - g (S a b) (S a b) := by
  have Q (u v k l : E₄) : direction u (direction v fun y => tensor G y k l) (F x) =
      d u (d v G) (F x) k l := by
    rw [dd_eq hG]; exact GaugeComparison.direction₂_entry hG _ _ _ _ _
  have T (a b c : E₄) : direction a (fun y => tensor G y b c) (F x) = d a G (F x) b c :=
    GaugeComparison.direction_entry hG _ _ _ _
  have h (v w a b : E₄) := (component_change hF hG x v w a b).2
  have h₁ : d a (d b (d a F)) x = d a (d a (d b F)) x := by rw [funext fun y => dd_symm hF b a y]
  have h₂ : d a (d b (d b F)) x = d b (d b (d a F)) x := by
    rw [dd_symm (smooth_d hF) a b,funext fun y => dd_symm hF a b y]
  dsimp only
  unfold principalCurvature christoffel
  simp only [Q,T]
  change d a (d b _) x - (d a (d a _) x + d b (d b _) x)/2 = _
  rw [h,h,h]
  dsimp only
  rw [h₁,h₂]
  simp only [dd_symm hF,hsym (F x),d_symm hsym hG]
  ring

end Petersen.ChartCurvature
