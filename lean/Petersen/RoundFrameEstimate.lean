import Petersen.ZeroPlaneEstimate
import Mathlib.Tactic.LinearCombination

/-! # A quadratic bound for all round-orthonormal frames of small bracket energy -/

noncomputable section
namespace Petersen.Background
open Matrix
open scoped Matrix

/-- A change of oriented orthonormal basis in a two-plane has rows
`(a,b)` and `(-b,a)`, where `a²+b²=1`. -/
def frameCombination {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : ℝ) (x y : V) : V :=
  a • x + b • y

private theorem combination_dot (a b c d : ℝ) (x y : Vec) :
    frameCombination a b x y ⬝ᵥ frameCombination c d x y =
      a*c*lengthSq x + (a*d+b*c)*(x ⬝ᵥ y) + b*d*lengthSq y := by
  simp only [frameCombination,add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul,lengthSq,dotProduct_comm y x]
  ring

private theorem rotate_scalars (m n k : ℝ) : ∃ a b : ℝ, a^2+b^2=1 ∧
    a*(-b)*m+(a*a+b*(-b))*k+b*a*n=0 := by
  let F (t : ℝ) := (1-t^2)*k+(n-m)*t
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hm : F (-1) = m-n := by dsimp [F]; ring
  have hp : F 1 = n-m := by dsimp [F]; ring
  have hz : 0 ∈ F '' Set.Icc (-1) 1 := by
    rcases le_total m n with h|h
    · apply intermediate_value_Icc (by norm_num) hc.continuousOn
      rw [Set.mem_Icc,hm,hp]; constructor <;> linarith
    · apply intermediate_value_Icc' (by norm_num) hc.continuousOn
      rw [Set.mem_Icc,hm,hp]; constructor <;> linarith
  obtain ⟨t,_,ht⟩ := hz
  let d := Real.sqrt (1+t^2)
  have hpos : 0 < 1+t^2 := by positivity
  have hd : 0 < d := Real.sqrt_pos.mpr hpos
  have hd₂ : d^2 = 1+t^2 := Real.sq_sqrt hpos.le
  refine ⟨1/d,t/d,?_,?_⟩
  · field_simp
    linarith
  · dsimp [F] at ht
    field_simp
    linarith

private theorem rotate_projected (x y : Vec) :
    ∃ a b : ℝ, a^2+b^2=1 ∧
      frameCombination a b x y ⬝ᵥ frameCombination (-b) a x y = 0 ∧
      lengthSq (frameCombination (-b) a x y) ≤ lengthSq (frameCombination a b x y) := by
  obtain ⟨a,b,hab,h⟩ := rotate_scalars (lengthSq x) (lengthSq y) (x ⬝ᵥ y)
  have he := (combination_dot a b (-b) a x y).trans h
  rcases le_total (lengthSq (frameCombination (-b) a x y)) (lengthSq (frameCombination a b x y)) with hk|hk
  · exact ⟨a,b,hab,he,hk⟩
  · have hn : frameCombination (-a) (-b) x y = -frameCombination a b x y := by
      simp [frameCombination,add_comm]
    refine ⟨-b,a,by linarith,?_,?_⟩
    · simpa [hn,dotProduct_comm (frameCombination (-b) a x y)] using he
    · simpa only [hn,lengthSq,neg_dotProduct,dotProduct_neg,neg_neg] using hk

private theorem combination_cross (a b : ℝ) (hab : a^2+b^2=1) (x y : Vec) :
    frameCombination a b x y ⨯₃ frameCombination (-b) a x y = x ⨯₃ y := by
  simp only [frameCombination,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    cross_self,smul_zero,zero_add,add_zero,← cross_anticomm x y,smul_neg,smul_smul]
  ext i
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination ((x ⨯₃ y) i) * hab

private theorem combination_round (a b c d : ℝ) (x y : Total) :
    round (frameCombination a b x y) (frameCombination c d x y) =
      a*c*round x x + (a*d+b*c)*round x y + b*d*round y y := by
  change frameCombination a b x.1 y.1 ⬝ᵥ frameCombination c d x.1 y.1 +
    frameCombination a b x.2 y.2 ⬝ᵥ frameCombination c d x.2 y.2 = _
  rw [combination_dot,combination_dot]; unfold round lengthSq; ring

private theorem combination_tangent {p x y : Total} (hx : tangent p x) (hy : tangent p y) (a b : ℝ) :
    tangent p (frameCombination a b x y) := by
  simp [tangent,frameCombination,dotProduct_add,dotProduct_smul,hx.1,hx.2,hy.1,hy.2]

private theorem combination_energy (p x y : Total) {a b : ℝ} (hab : a^2+b^2=1) (r : ℝ) :
    bracketEnergy p (frameCombination a b x y) (frameCombination (-b) a x y) r =
      bracketEnergy p x y r := by
  have hL (c d : ℝ) : momentum p (frameCombination c d x y) =
      frameCombination c d (momentum p x) (momentum p y) := by simp [frameCombination]
  change lengthSq (frameCombination a b x.1 y.1 ⨯₃ frameCombination (-b) a x.1 y.1) +
    lengthSq (frameCombination a b x.2 y.2 ⨯₃ frameCombination (-b) a x.2 y.2) +
    r * lengthSq (momentum p _ ⨯₃ momentum p _) = _
  simp only [hL, combination_cross a b hab]
  rfl

private theorem lengthSq_smul (a : ℝ) (x : Vec) : lengthSq (a • x) = a^2*lengthSq x := by
  simp [lengthSq,smul_dotProduct,dotProduct_smul,pow_two,mul_assoc]

private theorem scaled_bracketEnergy (p x y : Total) (a b r : ℝ) :
    bracketEnergy p (a • x) (b • y) r = a^2*b^2*bracketEnergy p x y r := by
  have h (u v : Vec) : lengthSq ((a • u) ⨯₃ (b • v)) = (a^2*b^2)*lengthSq (u ⨯₃ v) := by
    simp [map_smul,LinearMap.smul_apply,lengthSq_smul]; ring
  change lengthSq ((a • x.1) ⨯₃ (b • y.1)) + lengthSq ((a • x.2) ⨯₃ (b • y.2)) +
    r*lengthSq (momentum p (a • x) ⨯₃ momentum p (b • y)) = a^2*b^2*
      (lengthSq (x.1 ⨯₃ y.1) + lengthSq (x.2 ⨯₃ y.2) +
        r*lengthSq (momentum p x ⨯₃ momentum p y))
  simp only [map_smul (momentum p),h]; ring

private theorem bracketEnergy_nonneg (p x y : Total) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ bracketEnergy p x y r :=
  add_nonneg (add_nonneg (lengthSq_nonneg _) (lengthSq_nonneg _))
    (mul_nonneg hr (lengthSq_nonneg _))

private theorem dominant_lengths {p x y : Total} (hx : round x x = 1) (hy : round y y = 1)
    (hf : x.1 ⬝ᵥ y.1 = 0) (hs : x.2 ⬝ᵥ y.2 = 0) (hord : lengthSq y.1 ≤ lengthSq x.1)
    {r : ℝ} (hr : 0 < r) (hsmall : bracketEnergy p x y r < 1/4) :
    1/2 < lengthSq x.1 ∧ 1/2 < lengthSq y.2 := by
  change lengthSq (x.1 ⨯₃ y.1)+lengthSq (x.2 ⨯₃ y.2)+r*lengthSq _ < _ at hsmall
  simp only [lengthSq_cross x.1 y.1,lengthSq_cross x.2 y.2,hf,hs,zero_pow (by decide : 2 ≠ 0),sub_zero] at hsmall
  change lengthSq x.1 + lengthSq x.2 = 1 at hx
  change lengthSq y.1 + lengthSq y.2 = 1 at hy
  have hR := mul_nonneg hr.le (lengthSq_nonneg (momentum p x ⨯₃ momentum p y))
  constructor
  · by_contra! h
    have hg := mul_le_mul (show 1/2 ≤ lengthSq x.2 by linarith)
      (show 1/2 ≤ lengthSq y.2 by linarith) (by norm_num) (lengthSq_nonneg _)
    nlinarith [mul_nonneg (lengthSq_nonneg x.1) (lengthSq_nonneg y.1)]
  · by_contra! h
    have hg := mul_le_mul (show 1/2 ≤ lengthSq x.1 by linarith)
      (show 1/2 ≤ lengthSq y.1 by linarith) (by norm_num) (lengthSq_nonneg _)
    nlinarith [mul_nonneg (lengthSq_nonneg x.2) (lengthSq_nonneg y.2)]

private theorem scaled_unit_distance {u w : Vec} (hu : lengthSq u = 1) (hw : lengthSq w = 1)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    lengthSq (a • u-w) ≤ lengthSq (u-w)+(1-a^2) := by
  have heq : lengthSq (a • u-w) = a*lengthSq (u-w)+(1-a)^2 := by
    change u ⬝ᵥ u = 1 at hu
    change w ⬝ᵥ w = 1 at hw
    simp only [lengthSq,sub_dotProduct,dotProduct_sub, smul_dotProduct,dotProduct_smul,
      smul_eq_mul,hu,hw,dotProduct_comm w u]
    ring
  rw [heq]
  nlinarith [mul_nonneg (sub_nonneg.mpr ha') (lengthSq_nonneg (u-w)),
    mul_nonneg ha (sub_nonneg.mpr ha')]

/-- The estimate for a round-orthonormal, projection-orthogonal adapted frame,
in its original normalization. -/
private theorem close_orthogonal_frame {p x y : Total} (hp₁ : lengthSq p.1 = 1)
    (hp₂ : lengthSq p.2 = 1) (hx : round x x = 1) (hy : round y y = 1)
    (htx : tangent p x) (hty : tangent p y) (hf : x.1 ⬝ᵥ y.1 = 0) (hs : x.2 ⬝ᵥ y.2 = 0)
    (hord : lengthSq y.1 ≤ lengthSq x.1) {r : ℝ} (hr : 0 < r) (he : bracketEnergy p x y r < 1/4) :
    ∃ q u w : Vec, lengthSq q = 1 ∧ lengthSq u = 1 ∧ lengthSq w = 1 ∧ p.1 ⬝ᵥ u = 0 ∧
      q ⬝ᵥ w = 0 ∧ bracketEnergy (p.1,q) (u,0) (0,w) r = 0 ∧
      lengthSq (p.2-q) + round (x-(u,0)) (x-(u,0)) + round (y-(0,w)) (y-(0,w)) ≤
        8 * max 33 (16/r) * bracketEnergy p x y r := by
  obtain ⟨hx₁,hy₂⟩ := dominant_lengths hx hy hf hs hord hr he
  change lengthSq x.1+lengthSq x.2=1 at hx
  change lengthSq y.1+lengthSq y.2=1 at hy
  let a := Real.sqrt (lengthSq x.1)
  let b := Real.sqrt (lengthSq y.2)
  let X := a⁻¹ • x
  let Y := b⁻¹ • y
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have ha₂ : a^2 = lengthSq x.1 := Real.sq_sqrt (lengthSq_nonneg _)
  have hb₂ : b^2 = lengthSq y.2 := Real.sq_sqrt (lengthSq_nonneg _)
  have ha' : a ≤ 1 := by nlinarith [lengthSq_nonneg x.2]
  have hb' : b ≤ 1 := by nlinarith [lengthSq_nonneg y.1]
  have hX : a • X = x := by simp [X,smul_smul,ha.ne']
  have hY : b • Y = y := by simp [Y,smul_smul,hb.ne']
  have hU : lengthSq X.1 = 1 := by
    change lengthSq (a⁻¹ • x.1) = 1; rw [lengthSq_smul,← ha₂]; field_simp
  have hV : lengthSq Y.2 = 1 := by
    change lengthSq (b⁻¹ • y.2) = 1; rw [lengthSq_smul,← hb₂]; field_simp
  have hT : lengthSq Y.1 ≤ 1 := by
    change lengthSq (b⁻¹ • y.1) ≤ 1; rw [lengthSq_smul,inv_pow]
    apply (inv_mul_le_iff₀ (sq_pos_of_pos hb)).2; rw [hb₂,mul_one]; linarith
  have htx' : tangent p X := by simp [X,tangent,dotProduct_smul,htx.1,htx.2]
  have hty' : tangent p Y := by simp [Y,tangent,dotProduct_smul,hty.1,hty.2]
  have hf' : X.1 ⬝ᵥ Y.1 = 0 := by simp [X,Y,smul_dotProduct,dotProduct_smul,hf]
  have hs' : X.2 ⬝ᵥ Y.2 = 0 := by simp [X,Y,smul_dotProduct,dotProduct_smul,hs]
  obtain ⟨q,w,hq,hw,hqw,hz,hdis⟩ :=
    exists_close_zero_frame hp₁ hp₂ hU hV htx' hty' hf' hs' hT hr
  refine ⟨q,X.1,w,hq,hU,hw,htx'.1,hqw,hz,?_⟩
  have hl₁ : lengthSq x.2 ≤ lengthSq X.2 := by
    calc
      lengthSq x.2 = a^2*lengthSq X.2 := congrArg (fun z : Total => lengthSq z.2) hX.symm |>.trans (lengthSq_smul _ _)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (show a^2 ≤ 1 by linarith only [ha₂,hx,lengthSq_nonneg x.2]) (lengthSq_nonneg X.2)
  have hl₂ : lengthSq y.1 ≤ lengthSq Y.1 := by
    calc
      lengthSq y.1 = b^2*lengthSq Y.1 := congrArg (fun z : Total => lengthSq z.1) hY.symm |>.trans (lengthSq_smul _ _)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (show b^2 ≤ 1 by linarith only [hb₂,hy,lengthSq_nonneg y.1]) (lengthSq_nonneg Y.1)
  have hdist₁ := scaled_unit_distance hU hU ha.le ha'
  have hdist₂ := scaled_unit_distance hV hw hb.le hb'
  have hX₁ : a • X.1 = x.1 := congrArg Prod.fst hX
  have hY₂ : b • Y.2 = y.2 := congrArg Prod.snd hY
  rw [hX₁,sub_self,show lengthSq (0:Vec)=0 by simp [lengthSq]] at hdist₁
  rw [hY₂] at hdist₂
  have hproduct : (1/4 : ℝ) ≤ a^2*b^2 := by
    have := mul_le_mul hx₁.le hy₂.le (by norm_num) (lengthSq_nonneg x.1)
    rw [ha₂,hb₂]; linarith
  have heq := scaled_bracketEnergy p X Y a b r
  rw [hX,hY] at heq
  have henergy : bracketEnergy p X Y r ≤ 4*bracketEnergy p x y r := by
    linarith only [heq,mul_le_mul_of_nonneg_right hproduct (bracketEnergy_nonneg p X Y hr.le)]
  let K := max 33 (16/r)
  have hK : 0 ≤ K := le_trans (by norm_num : (0:ℝ) ≤ 33) (le_max_left _ _)
  have henergy' := mul_le_mul_of_nonneg_left henergy hK
  change lengthSq (p.2-q)+lengthSq X.2+lengthSq Y.1+lengthSq (Y.2-w) ≤ K*bracketEnergy p X Y r at hdis
  change lengthSq (p.2-q) + (lengthSq (x.1-X.1)+lengthSq (x.2-0)) +
    (lengthSq (y.1-0)+lengthSq (y.2-w)) ≤ 8*K*bracketEnergy p x y r
  simp only [sub_zero]
  linarith only [hdist₁,hdist₂,ha₂,hb₂,hx,hy,hl₁,hl₂,hdis,henergy',lengthSq_nonneg (p.2-q),lengthSq_nonneg (Y.2-w)]

/-- Any round-orthonormal tangent pair of bracket energy below 1/4 can be
rotated within its plane to a basis close to a unit split zero frame. The
estimate controls the displacement of both base points and both frame vectors. -/
theorem round_frame_close_to_zero {p x y : Total} (hp₁ : lengthSq p.1 = 1)
    (hp₂ : lengthSq p.2 = 1) (hx : round x x = 1) (hy : round y y = 1)
    (hxy : round x y = 0) (htx : tangent p x) (hty : tangent p y)
    {r : ℝ} (hr : 0 < r) (he : bracketEnergy p x y r < 1/4) :
    ∃ (a b : ℝ) (q u w : Vec), a^2+b^2=1 ∧ lengthSq q = 1 ∧ lengthSq u = 1 ∧
      lengthSq w = 1 ∧ p.1 ⬝ᵥ u = 0 ∧ q ⬝ᵥ w = 0 ∧
      bracketEnergy (p.1,q) (u,0) (0,w) r = 0 ∧
      let X := frameCombination a b x y - (u,0)
      let Y := frameCombination (-b) a x y - (0,w)
      lengthSq (p.2-q) + round X X + round Y Y ≤ 8*max 33 (16/r)*bracketEnergy p x y r := by
  obtain ⟨a,b,hab,hf,hord⟩ := rotate_projected x.1 y.1
  let X := frameCombination a b x y
  let Y := frameCombination (-b) a x y
  have hX : round X X = 1 := by dsimp only [X]; rw [combination_round,hx,hy,hxy]; linarith only [hab]
  have hY : round Y Y = 1 := by dsimp only [Y]; rw [combination_round,hx,hy,hxy]; linarith only [hab]
  have hXY : round X Y = 0 := by dsimp only [X,Y]; rw [combination_round,hx,hy,hxy]; ring
  have hf' : X.1 ⬝ᵥ Y.1 = 0 := hf
  have hs : X.2 ⬝ᵥ Y.2 = 0 := by unfold round at hXY; linarith
  have henergy : bracketEnergy p X Y r = bracketEnergy p x y r := combination_energy p x y hab r
  obtain ⟨q,u,w,hq,hu,hw,hpu,hqw,hz,hdis⟩ := close_orthogonal_frame hp₁ hp₂ hX hY
    (combination_tangent htx hty _ _) (combination_tangent htx hty _ _)
    hf' hs hord hr (henergy.trans_lt he)
  exact ⟨a,b,q,u,w,hab,hq,hu,hw,hpu,hqw,hz,henergy ▸ hdis⟩

end Petersen.Background
