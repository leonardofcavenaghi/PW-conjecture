import Petersen.CheegerCurvatureEntries
import Petersen.PlaneProjectionEstimate

/-! # Nonnegative background curvature and its quadratic bound at t=1 -/

noncomputable section
namespace Petersen.Certificate.CheegerCurvature
open Petersen.Background
open Petersen.Certificate.BackgroundJets
open scoped Matrix

/-- Curvature numerator evaluated by the Riemann matrix on a decomposable
bivector in the normalized sphere chart. -/
def chartNumerator (c s : ℝ) (x y : Certificate.Vec) : ℝ :=
  ∑ i : Ix, ∑ j : Ix, area x y (pairs i).1 (pairs i).2 *
    area x y (pairs j).1 (pairs j).2 * riemann c s (pairs i).1 (pairs i).2 (pairs j).1 (pairs j).2

theorem wedge_zero (x y : Certificate.Vec) :
    ∑ i : Ix, ∑ j : Ix, area x y (pairs i).1 (pairs i).2 *
      area x y (pairs j).1 (pairs j).2 * wedgeSign i j = 0 := by
  simp [Fin.sum_univ_succ,pairs,wedgeSign,area]
  ring

/-- Inverse half-cometric applied to an arbitrary coordinate vector. -/
def flat (c : ℝ) (x : Certificate.Vec) : Certificate.Vec :=
  ![(2*x 0-x 2)/3,(2*x 1-c*x 3)/(4-c*c),
    (2*x 2-x 0)/3,(2*x 3-c*x 1)/(4-c*c)]

def combine (I : Finset Ix) (m : Ix → ℝ) (f : Ix → Forms) : Forms :=
  ⟨∑ i ∈ I, m i*(f i).first,∑ i ∈ I, m i*(f i).second,
    fun k => ∑ i ∈ I, m i*(f i).lie k,fun k => ∑ i ∈ I, m i*(f i).vertical k⟩

private theorem combine_pairing_left (c s : ℝ) (I : Finset Ix) (m : Ix → ℝ) (f : Ix → Forms)
    (g : Forms) : pairing c s (combine I m f) g = ∑ i ∈ I, m i*pairing c s (f i) g := by
  induction I using Finset.induction_on with
  | empty => simp [pairing,combine,verticalPair,axisCorrection,dot3]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,← ih]
    simp [pairing,combine,verticalPair,axisCorrection,dot3,Finset.sum_insert hi]
    ring

private theorem pairing_comm (c s : ℝ) (f g : Forms) : pairing c s f g = pairing c s g f := by
  simp [pairing,verticalPair,axisCorrection,dot3]; ring

private theorem combine_pairing (c s : ℝ) (m : Ix → ℝ) (f : Ix → Forms) :
    pairing c s (combine Finset.univ m f) (combine Finset.univ m f) =
      ∑ i : Ix, ∑ j : Ix, m i*m j*pairing c s (f i) (f j) := by
  rw [combine_pairing_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairing_comm,combine_pairing_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pairing_comm c s (f j)]; ring

set_option maxHeartbeats 6000000 in
private theorem combine_forms (c s : ℝ) (x y : Certificate.Vec) :
    combine Finset.univ (fun i => area x y (pairs i).1 (pairs i).2) (columnForms c s) =
      frameForms c s (flat c x) (flat c y) := by
  apply Forms.mk.injEq .. |>.mpr
  dsimp only [combine,frameForms]
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | (funext k; fin_cases k) | skip
  all_goals simp [Fin.sum_univ_succ,pairs,area,columnForms,frameForms,axisMomentum,flatColumn,flat,cross3]
  all_goals ring

/-- Exact horizontal curvature identity at t=1 for every chart tangent pair. -/
theorem chartNumerator_eq {c s : ℝ} (h : c^2+s^2=1) (x y : Certificate.Vec) :
    chartNumerator c s x y =
      pairing c s (frameForms c s (flat c x) (flat c y)) (frameForms c s (flat c x) (flat c y)) := by
  let m (i : Ix) := area x y (pairs i).1 (pairs i).2
  rw [← combine_forms,combine_pairing]
  unfold chartNumerator
  change (∑ i : Ix, ∑ j : Ix, m i*m j*_) = _
  calc
    _ = (∑ i : Ix, ∑ j : Ix, m i*m j*pairing c s (columnForms c s i) (columnForms c s j)) -
        (∑ i : Ix, ∑ j : Ix, m i*m j*wedgeSign i j)*(c/(4-c*c)^2) := by
      simp only [Finset.sum_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [riemann_entry h]; ring
    _ = _ := by rw [show (∑ i : Ix, ∑ j : Ix, m i*m j*wedgeSign i j) = 0 from wedge_zero x y]; ring

private theorem verticalPair_nonneg {c s : ℝ} (h : c^2+s^2=1) (u : Ax) :
    0 ≤ verticalPair c s u u := by
  have hd : 0 < 4-c*c := by nlinarith [sq_nonneg s]
  let U := dot3 ![1,0,0] u
  let V := dot3 ![c,s,0] u
  have hcorr : 0 ≤ axisCorrection 2 c ![1,0,0] ![c,s,0] u u := by
    change 0 ≤ 2*(U*U+V*V)+c*(U*V+V*U)
    have h₂ : 0 ≤ 2-c^2 := by nlinarith [sq_nonneg s]
    nlinarith only [sq_nonneg (U+c*V),sq_nonneg U,mul_nonneg h₂ (sq_nonneg V)]
  unfold verticalPair
  have hdot : 0 ≤ dot3 u u := by dsimp [dot3]; linarith [mul_self_nonneg (u 0),mul_self_nonneg (u 1),mul_self_nonneg (u 2)]
  positivity

/-- The normalized-chart Riemann numerator bounds the two product curvature
terms and one quarter of the commutator square, including the metric's overall
factor of 1/2. -/
theorem chartNumerator_lower {c s : ℝ} (h : c^2+s^2=1) (x y : Certificate.Vec) :
    let f := frameForms c s (flat c x) (flat c y)
    (f.first^2 + f.second^2 + dot3 f.lie f.lie/4)/2 ≤ chartNumerator c s x y := by
  rw [chartNumerator_eq h]
  dsimp only
  let f := frameForms c s (flat c x) (flat c y)
  change (f.first^2+f.second^2+dot3 f.lie f.lie/4)/2 ≤ pairing c s f f
  unfold pairing
  linarith only [verticalPair_nonneg h f.vertical]

/-- Ambient point and tangent frame of the two normalized charts. -/
def center (c s : ℝ) : Background.Total := (![1,0,0],![c,s,0])
def embed (c s : ℝ) (x : Certificate.Vec) : Background.Total :=
  (![0,x 0,x 1],![-s*x 2,c*x 2,x 3])

theorem embed_tangent (c s : ℝ) (x : Certificate.Vec) :
    tangent (center c s) (embed c s x) := by
  simp [tangent,center,embed]
  ring

theorem embed_momentum {c s : ℝ} (h : c^2+s^2=1) (x : Certificate.Vec) :
    momentum (center c s) (embed c s x) = axisMomentum c s x := by
  ext i; fin_cases i <;> simp [momentum,embed,center,axisMomentum,cross_apply] <;> grind only

theorem flat_cometric {c s : ℝ} (h : c^2+s^2=1) (x : Certificate.Vec) :
    cometricHalf (center c s) 1 (embed c s (flat c x)) = embed c s x := by
  have hd : 4-c*c ≠ 0 := by nlinarith [sq_nonneg s]
  change embed c s (flat c x) + (1:ℝ) • rotation (center c s)
    (momentum (center c s) (embed c s (flat c x))) = _
  rw [embed_momentum h,one_smul]
  ext i <;> fin_cases i <;> simp [embed,rotation,center,axisMomentum,flat,cross_apply] <;>
    field_simp [hd] <;> grind only

theorem bracketEnergy_embed {c s : ℝ} (h : c^2+s^2=1) (x y : Certificate.Vec) (r : ℝ) :
    let f := frameForms c s x y
    bracketEnergy (center c s) (embed c s x) (embed c s y) r =
      f.first^2+f.second^2+r*dot3 f.lie f.lie := by
  dsimp only
  unfold bracketEnergy
  rw [embed_momentum h,embed_momentum h]
  simp [frameForms,embed,axisMomentum,cross_apply,cross3,area,dot3]
  linear_combination (x 2*y 3-x 3*y 2)^2 * h

/-- Half of the ambient bracket energy is a lower bound for the full
normalized-chart numerator at the two deformed vectors. -/
theorem bracketEnergy_le_chartNumerator {c s : ℝ} (h : c^2+s^2=1) (x y : Certificate.Vec) :
    bracketEnergy (center c s) (embed c s (flat c x)) (embed c s (flat c y)) (1/4) / 2 ≤
      chartNumerator c s x y := by
  rw [bracketEnergy_embed h]
  have H := chartNumerator_lower h x y
  dsimp only at H
  linarith only [H]

/-- At every base angle the true kernel of the normalized-chart curvature
numerator equals the bracket-energy kernel. -/
theorem chartNumerator_zero_iff {c s : ℝ} (h : c^2+s^2=1) (x y : Certificate.Vec) :
    chartNumerator c s x y = 0 ↔
      bracketEnergy (center c s) (embed c s (flat c x)) (embed c s (flat c y)) (1/4) = 0 := by
  let f := frameForms c s (flat c x) (flat c y)
  have hdot : dot3 f.lie f.lie = lengthSq f.lie := by simp [dot3,lengthSq,Matrix.vec3_dotProduct]
  have he : bracketEnergy (center c s) (embed c s (flat c x)) (embed c s (flat c y)) (1/4) =
      f.first^2+f.second^2+(1/4)*dot3 f.lie f.lie := bracketEnergy_embed h _ _ _
  have hd : 0 ≤ dot3 f.lie f.lie := hdot ▸ lengthSq_nonneg _
  constructor
  · intro hz
    have hle := bracketEnergy_le_chartNumerator h x y
    rw [hz,he] at hle
    rw [he]
    linarith only [hle,sq_nonneg f.first,sq_nonneg f.second,hd]
  · intro hz
    rw [he] at hz
    have hf : f.first = 0 := by nlinarith only [hz,sq_nonneg f.second,hd]
    have hs : f.second = 0 := by nlinarith only [hz,sq_nonneg f.first,hd]
    have hl : f.lie = 0 := by
      apply dotProduct_self_eq_zero.mp
      change lengthSq f.lie = 0
      linarith only [hdot,hz,sq_nonneg f.first,sq_nonneg f.second,hd]
    have hv : f.vertical = 0 := by
      change ![2*(f.first+c*f.second)+f.lie 0,2*s*f.second+f.lie 1,f.lie 2] = 0
      rw [hf,hs,hl]; ext i; fin_cases i <;> simp
    rw [chartNumerator_eq h]
    change pairing c s f f = 0
    simp [pairing,hf,hs,hl,hv,verticalPair,dot3,axisCorrection]

/-- The zero planes of the normalized-chart curvature numerator are precisely
the angular planes of the equatorial products. -/
theorem chartNumerator_zero_iff_angular {c s : ℝ} (h : c^2+s^2=1) (x y : Certificate.Vec)
    (hi : LinearIndependent ℝ ![embed c s (flat c x),embed c s (flat c y)]) :
    chartNumerator c s x y = 0 ↔ ∃ b, Equatorial (center c s) b ∧
      Submodule.span ℝ {embed c s (flat c x),embed c s (flat c y)} = angularPlane (center c s) b := by
  rw [chartNumerator_zero_iff h]
  apply bracketEnergy_zero_iff_angular _ _ _ _ _ (embed_tangent ..) (embed_tangent ..) hi (by norm_num)
  · norm_num [center]
  · simp [center]
    nlinarith only [h]

/-- Uniform quadratic control by the calculated Riemann numerator at t=1.
Coordinates are normalized by requiring that their inverse half-cometric
images form a round-orthonormal frame. The constant includes the 1/2 overall
rescaling of the metric. -/
theorem chartNumerator_controls_displacement {c s : ℝ} (h : c^2+s^2=1) (x y : Certificate.Vec)
    (hxx : round (embed c s (flat c x)) (embed c s (flat c x)) = 1)
    (hyy : round (embed c s (flat c y)) (embed c s (flat c y)) = 1)
    (hxy : round (embed c s (flat c x)) (embed c s (flat c y)) = 0)
    (hsmall : chartNumerator c s x y < 1/8) :
    ∃ (a b : ℝ) (q u w : Ax), a^2+b^2=1 ∧ lengthSq q = 1 ∧ lengthSq u = 1 ∧
      lengthSq w = 1 ∧ (center c s).1 ⬝ᵥ u = 0 ∧ q ⬝ᵥ w = 0 ∧
      bracketEnergy ((center c s).1,q) (u,0) (0,w) (1/4) = 0 ∧
      let U := embed c s (flat c x)
      let V := embed c s (flat c y)
      let X := frameCombination a b U V - (u,0)
      let Y := frameCombination (-b) a U V - (0,w)
      lengthSq ((center c s).2-q) + round X X + round Y Y ≤ 1024*chartNumerator c s x y := by
  have hp : lengthSq (center c s).1 = 1 := by norm_num [lengthSq,center]
  have hq : lengthSq (center c s).2 = 1 := by simp [lengthSq,center]; nlinarith only [h]
  have hle := bracketEnergy_le_chartNumerator h x y
  obtain ⟨a,b,q,u,w,hab,hq,hu,hw,hpu,hqw,hz,hd⟩ := round_frame_close_to_zero hp hq hxx hyy hxy
    (embed_tangent ..) (embed_tangent ..) (by norm_num : (0:ℝ) < 1/4) (by linarith only [hsmall,hle])
  refine ⟨a,b,q,u,w,hab,hq,hu,hw,hpu,hqw,hz,?_⟩
  dsimp only at hd ⊢
  norm_num at hd
  linarith only [hd,hle]

/-- The Grassmann plane, measured by its orthogonal projector on ambient unit
probes, and the base point are jointly controlled by the curvature numerator. -/
theorem chartNumerator_controls_projection {c s : ℝ} (h : c^2+s^2=1) (x y : Certificate.Vec)
    (hxx : round (embed c s (flat c x)) (embed c s (flat c x)) = 1)
    (hyy : round (embed c s (flat c y)) (embed c s (flat c y)) = 1)
    (hxy : round (embed c s (flat c x)) (embed c s (flat c y)) = 0)
    (hsmall : chartNumerator c s x y < 1/8) :
    ∃ q u w : Ax, lengthSq q = 1 ∧ lengthSq u = 1 ∧ lengthSq w = 1 ∧
      (center c s).1 ⬝ᵥ u = 0 ∧ q ⬝ᵥ w = 0 ∧
      bracketEnergy ((center c s).1,q) (u,0) (0,w) (1/4) = 0 ∧
      ∀ z, round z z = 1 →
        lengthSq ((center c s).2-q) +
          (projectionForm (embed c s (flat c x)) (embed c s (flat c y)) z -
            projectionForm (u,0) (0,w) z)^2 ≤ 8192*chartNumerator c s x y := by
  have hp : lengthSq (center c s).1 = 1 := by norm_num [lengthSq,center]
  have hq : lengthSq (center c s).2 = 1 := by simp [lengthSq,center]; nlinarith only [h]
  have hle := bracketEnergy_le_chartNumerator h x y
  obtain ⟨q,u,w,hq,hu,hw,hpu,hqw,hz,hd⟩ := close_zero_projection hp hq hxx hyy hxy
    (embed_tangent ..) (embed_tangent ..) (by norm_num : (0:ℝ) < 1/4) (by linarith only [hsmall,hle])
  refine ⟨q,u,w,hq,hu,hw,hpu,hqw,hz,?_⟩
  intro z hz
  have H := hd z hz
  norm_num at H
  linarith only [H,hle]

end Petersen.Certificate.CheegerCurvature
