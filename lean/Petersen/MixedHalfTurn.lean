import Petersen.ReflectionCDAssembly
import Petersen.ReflectionTensors
import Petersen.AngularAxis
import Petersen.AntipodalMixedMean

/-! # The simultaneous equatorial half-turn in the normalized ad and bd channels -/

noncomputable section
open Matrix
open scoped Matrix
namespace Petersen.MixedHalfTurn
open Background Perturbation Reflection RotationExpansion AngularChart AngularVariation
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

def turn : V₃ →L[ℝ] V₃ := -(reflect ez).toContinuousLinearMap
abbrev bothTurn := RotationExpansion.diagonal turn

theorem turn_apply (v : V₃) : turn v = -reflect ez v := rfl
theorem bothTurn_apply (v : T) : bothTurn v = -both ez v := rfl
private theorem north_unit : ez ⬝ᵥ ez = 1 := by norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
@[simp] theorem turn_z : turn ez = ez := by
  rw [turn_apply,reflect_apply,north_unit,mul_one]; module
@[simp] theorem turn_x : turn ex = -ex := by
  have hx : ez ⬝ᵥ ex=0 := by norm_num [ez,ex,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  simp [turn_apply,reflect_apply,hx]

theorem turn_dot (v w : V₃) : turn v ⬝ᵥ turn w = v ⬝ᵥ w := by
  simp [turn_apply,neg_dotProduct,dotProduct_neg,dot_reflect north_unit]

theorem turn_cross (v w : V₃) : turn (v ⨯₃ w) = turn v ⨯₃ turn w := by
  simp only [turn_apply,map_neg,LinearMap.neg_apply,neg_neg]
  exact (cross_reflect north_unit v w).symm

theorem turn_metric (p X Y : T) {t : ℝ} (ht : 0<t) :
    metric (bothTurn p) ht (bothTurn X) (bothTurn Y) = metric p ht X Y := metric_diagonal turn turn_dot p X Y ht

theorem turnK (p : T) (a : V₃) : rotation (bothTurn p) (turn a) = bothTurn (rotation p a) :=
  Prod.ext (turn_cross a p.1).symm (turn_cross a p.2).symm

theorem turnV (p : T) (a : V₃) : V (bothTurn p) (turn a) = bothTurn (V p a) :=
  Prod.ext turn.map_zero.symm (turn_cross a p.2).symm

theorem turnJ (p : T) (a : V₃) : J (bothTurn p) (turn a) = bothTurn (J p a) := by
  apply Prod.ext (turn_cross a p.1).symm
  change -(turn a ⨯₃ turn p.2) = turn (-(a ⨯₃ p.2))
  rw [map_neg,turn_cross]

/-- The complete first perturbation for the two normalized odd channels and
the principal d-channel. Its mixed quadratic coefficients are polarized by
varying the sign of d. -/
def linearTerm (p : T) {t : ℝ} (ht : 0<t) (A B d : ℝ) : Tensor :=
  A • tensorAWith p ht ez + B • tensorBWith p ht ez +
    d • sym (flat p ht (rotation p ex)) (flat p ht (V p ez))

theorem linearTerm_turn (p X Y : T) {t : ℝ} (ht : 0<t) (A B d : ℝ) :
    linearTerm (bothTurn p) ht A B d (bothTurn X) (bothTurn Y) = linearTerm p ht A B (-d) X Y := by
  let R := bothTurn
  have hK (a : V₃) (Z : T) : flat (R p) ht (rotation (R p) (turn a)) (R Z) = flat p ht (rotation p a) Z := by
    rw [turnK]; exact turn_metric _ _ _ ht
  have hJ (a : V₃) (Z : T) : flat (R p) ht (J (R p) (turn a)) (R Z) = flat p ht (J p a) Z := by
    rw [turnJ]; exact turn_metric _ _ _ ht
  have hV (a : V₃) (Z : T) : flat (R p) ht (V (R p) (turn a)) (R Z) = flat p ht (V p a) Z := by
    rw [turnV]; exact turn_metric _ _ _ ht
  have he (Z : T) : flat (R p) ht (rotation (R p) ex) (R Z) = -flat p ht (rotation p ex) Z := by
    have h := hK (-ex) Z
    simp only [map_neg,turn_x,neg_neg] at h
    exact h.trans (by change metric _ _ (-_) _ = -metric _ _ _ _; simp only [←Cheeger.ambientForm_apply ht,map_neg,ContinuousLinearMap.neg_apply])
  have hsum : (R p).1+(R p).2 = turn (p.1+p.2) := (turn.map_add _ _).symm
  have hsub : (R p).2-(R p).1 = turn (p.2-p.1) := (turn.map_sub _ _).symm
  have hdot : (R p).1 ⬝ᵥ (R p).2 = p.1 ⬝ᵥ p.2 := turn_dot _ _
  have hKz (Z : T) := hK ez Z
  have hJz (Z : T) := hJ ez Z
  have hVz (Z : T) := hV ez Z
  simp only [turn_z] at hKz hJz hVz
  change linearTerm (R p) _ _ _ _ (R X) (R Y) = _
  simp only [linearTerm,tensorAWith,tensorBWith,sym_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    hsum,hsub,hdot,hK,hV,hKz,hVz,hJz,he,smul_eq_mul,nsmul_eq_mul]
  ring

/-- The same normal graph coordinates are used after rotating both sphere
centers. Angular and latitude increments both have unchanged signs. -/
theorem param_turn (p : T) (x : E₄) : param (bothTurn p) ez x = bothTurn (param p ez x) := by
  have h (a : V₃) (s l : ℝ) : sphereVector (turn a) ez s l = turn (sphereVector a ez s l) := by
    simp only [sphereVector,circle,map_add,map_smul,turn_cross,turn_z]
  exact Prod.ext (h _ _ _) (h _ _ _)

theorem deriv_param_turn (p : T) (x u : E₄) :
    fderiv ℝ (param (bothTurn p) ez) x u = bothTurn (fderiv ℝ (param p ez) x u) := by
  have he : param (bothTurn p) ez = bothTurn ∘ param p ez := funext (param_turn p)
  rw [he,fderiv_comp x bothTurn.differentiableAt ((param_smooth p ez).differentiable (by simp) _),bothTurn.fderiv]
  rfl

end Petersen.MixedHalfTurn
