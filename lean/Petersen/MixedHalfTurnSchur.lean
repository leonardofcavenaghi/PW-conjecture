import Petersen.MixedHalfTurn

/-! # Simultaneous half-turn covariance after the nonlinear Schur assembly -/

noncomputable section
open Matrix
open scoped Matrix
namespace Petersen.MixedHalfTurn
open Background Perturbation Reflection MetricFamily EquatorConjugation
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

/-- A fixed second-order tensor can include the relative-angle corrections
and the pure d² tensor. The mixed normalized first-order tests vary only d's sign. -/
def prescribed (p : T) {t : ℝ} (ht : 0<t) (Q : T → Tensor) (A B d s : ℝ) : Tensor :=
  (Cheeger.ambientForm t p).toLinearMap₁₂ + s • linearTerm p ht A B d + s^2 • Q p

theorem prescribed_turn (Q : T → Tensor) (hQ : ∀ p u v, Q (bothTurn p) (bothTurn u) (bothTurn v) = Q p u v)
    (p X Y : T) {t : ℝ} (ht : 0<t) (A B d s : ℝ) :
    prescribed (bothTurn p) ht Q A B d s (bothTurn X) (bothTurn Y) = prescribed p ht Q A B (-d) s X Y := by
  simp only [prescribed,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.toLinearMap₁₂_apply,
    Cheeger.ambientForm_apply ht,turn_metric,linearTerm_turn,hQ]

private def mixed (p : T) (S : Tensor) : Block₃ :=
  (S.comp (LinearMap.inl ℝ V₃ V₃) ((LinearMap.inr ℝ V₃ V₃).comp (tangentProjection p.2))).toMatrix'

private def vertical (p : T) (S : Tensor) : Block₃ :=
  let j := (LinearMap.inr ℝ V₃ V₃).comp (tangentProjection p.2)
  (S.comp j j+(dotProductBilin ℝ ℝ p.2).smulRight (dotProductBilin ℝ ℝ p.2)).toMatrix'

private theorem pair_mixed (p : T) (S : Tensor) (u v : V₃) :
    Schur.pair (mixed p S) u v = S (u,0) (0,tangentProjection p.2 v) := by
  rw [mixed,Schur.pair,←Matrix.toBilin'_apply',Matrix.toBilin'_toMatrix']; rfl

private theorem pair_vertical (p : T) (S : Tensor) (u v : V₃) :
    Schur.pair (vertical p S) u v = S (0,tangentProjection p.2 u) (0,tangentProjection p.2 v) + (p.2 ⬝ᵥ u)*(p.2 ⬝ᵥ v) := by
  rw [vertical,Schur.pair,←Matrix.toBilin'_apply',Matrix.toBilin'_toMatrix']; rfl

private theorem turn_pair (M : Block₃) (x y : V₃) : Schur.pair (conjugate M) x y = Schur.pair M (turn x) (turn y) := by
  rw [conjugate_pair]
  simp only [turn_apply,Schur.pair,Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]

private theorem conjugate_turn {M N : Block₃} (h : ∀ x y, Schur.pair M (turn x) (turn y) = Schur.pair N x y) : conjugate M = N := by
  apply Matrix.ext; intro i j
  rw [←pair_single (conjugate M) i j,←pair_single N i j,turn_pair,h]

private theorem tangent_turn (n v : V₃) : tangentProjection (turn n) (turn v) = turn (tangentProjection n v) := by
  simp [tangentProjection_apply,turn_dot]

/-- Radial stabilization and nonlinear assembly commute with the simultaneous
half-turn for any covariant pair of input tensors and base blocks. -/
def complete (p : T) (S : Tensor) (A : Block₃) :=
  let M := mixed p S
  let C := vertical p S
  blockCLM (Schur.upperBlock A M C) M C

theorem complete_turn (p X Y : T) (S S' : Tensor) (A A' : Block₃)
    (hS : ∀ U V, S (bothTurn U) (bothTurn V) = S' U V)
    (ha : ∀ x y, Schur.pair A (turn x) (turn y) = Schur.pair A' x y) :
    complete (bothTurn p) S A (bothTurn X) (bothTurn Y) = complete p S' A' X Y := by
  let M := mixed (bothTurn p) S
  let C := vertical (bothTurn p) S
  let M' := mixed p S'
  let C' := vertical p S'
  have zeroL (v : V₃) : bothTurn (0,v) = (0,turn v) := Prod.ext turn.map_zero rfl
  have zeroR (v : V₃) : bothTurn (v,0) = (turn v,0) := Prod.ext rfl turn.map_zero
  have hm : conjugate M = M' := by
    apply conjugate_turn; intro x y
    dsimp only [M,M']
    rw [pair_mixed,pair_mixed]
    change S (turn x,0) (0,tangentProjection (turn p.2) (turn y)) = _
    rw [tangent_turn,←zeroL,←zeroR,hS]
  have hc : conjugate C = C' := by
    apply conjugate_turn; intro x y
    dsimp only [C,C']
    rw [pair_vertical,pair_vertical]
    change S (0,tangentProjection (turn p.2) (turn x)) (0,tangentProjection (turn p.2) (turn y)) +
      (turn p.2 ⬝ᵥ turn x)*(turn p.2 ⬝ᵥ turn y) = _
    rw [tangent_turn,tangent_turn,←zeroL,←zeroL,hS,turn_dot,turn_dot]
  have hU := conjugate_upper A M C
  rw [conjugate_turn ha,hm,hc] at hU
  change blockCLM _ M C _ _ = blockCLM _ M' C' _ _
  simp only [blockCLM_apply,Schur.blockForm]
  change Schur.pair _ (turn X.1) (turn Y.1) + Schur.pair _ (turn X.1) (turn Y.2) +
    Schur.pair _ (turn Y.1) (turn X.2) + Schur.pair _ (turn X.2) (turn Y.2) = _
  rw [←turn_pair,←turn_pair,←turn_pair,←turn_pair,hU,hm,hc]

/-- The full radial-stabilized Schur metric for the normalized Section 6.3
test, with the unchanged round base. -/
def form (p : T) {t : ℝ} (ht : 0<t) (Q : T → Tensor) (A B d s : ℝ) :=
  complete p (prescribed p ht Q A B d s) (Antipodal.abBase t)

theorem form_turn (Q : T → Tensor) (hQ : ∀ p u v, Q (bothTurn p) (bothTurn u) (bothTurn v) = Q p u v)
    (p X Y : T) {t : ℝ} (ht : 0<t) (A B d s : ℝ) :
    form (bothTurn p) ht Q A B d s (bothTurn X) (bothTurn Y) = form p ht Q A B (-d) s X Y := by
  apply complete_turn _ _ _ _ _ _ _ (prescribed_turn Q hQ p · · ht A B d s)
  intro x y
  simp only [Antipodal.abBase,Schur.pair,← Matrix.toBilin'_apply',Matrix.toBilin'_toMatrix',
      LinearMap.smul_apply,smul_eq_mul]
  exact congrArg ((2*(1+t))⁻¹ * ·) (turn_dot x y)

end Petersen.MixedHalfTurn
