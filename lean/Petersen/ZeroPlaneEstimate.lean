import Petersen.ZeroPlanes

/-! # Quadratic control of the bracket energy near the angular planes

All squared lengths below are for the ambient Euclidean inner product. Reflecting
one orthonormal sphere frame moves it into the great circle normal to the first
frame's momentum. The size of this displacement is bounded by the squared
commutator of the two unit momenta.
-/

noncomputable section
namespace Petersen.Background
open Matrix
open scoped Matrix

def lengthSq (v : Vec) : ℝ := v ⬝ᵥ v

private theorem self_dot (a : Vec) : a ⬝ᵥ a = lengthSq a := rfl

theorem lengthSq_nonneg (v : Vec) : 0 ≤ lengthSq v := by
  unfold lengthSq
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem lengthSq_cross (a b : Vec) :
    lengthSq (a ⨯₃ b) = lengthSq a * lengthSq b - (a ⬝ᵥ b)^2 := by
  simp [lengthSq, cross_dot_cross, dotProduct_comm b a, pow_two]

private theorem cross_le (a b : Vec) :
    lengthSq (a ⨯₃ b) ≤ lengthSq a * lengthSq b := by
  rw [lengthSq_cross]; linarith [sq_nonneg (a ⬝ᵥ b)]

private theorem sq_dot_le (a b : Vec) :
    (a ⬝ᵥ b)^2 ≤ lengthSq a * lengthSq b := by
  linarith [lengthSq_cross a b, lengthSq_nonneg (a ⨯₃ b)]

private theorem sq_dot_perp {a b z : Vec} (ha : lengthSq a = 1) (hb : lengthSq b = 1)
    (hz : lengthSq z = 1) (hzb : z ⬝ᵥ b = 0) :
    (z ⬝ᵥ a)^2 ≤ lengthSq (a ⨯₃ b) := by
  let s := a ⬝ᵥ b
  have h := sq_dot_le z (a - s • b)
  simp only [dotProduct_sub, dotProduct_smul, hzb,smul_eq_mul,mul_zero,sub_zero,hz,one_mul] at h
  have hl : lengthSq (a - s • b) = 1 - s^2 := by
    change (a - s • b) ⬝ᵥ (a - s • b) = _
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      self_dot,ha,hb,dotProduct_comm b a]
    dsimp [s]; ring
  simpa [lengthSq_cross,hl,ha,hb,s] using h

/-- Reflect across the plane orthogonal to a+b. The second unit axis is
sent to the negative of the first. -/
private def align (a b z : Vec) : Vec :=
  z - ((z ⬝ᵥ (a+b))/(1+a ⬝ᵥ b)) • (a+b)

private theorem align_dot {a b : Vec} (ha : lengthSq a = 1) (hb : lengthSq b = 1)
    (hs : 0 ≤ a ⬝ᵥ b) (z w : Vec) : align a b z ⬝ᵥ align a b w = z ⬝ᵥ w := by
  let W := a+b
  let d := 1+a ⬝ᵥ b
  have hd : d ≠ 0 := by dsimp [d]; linarith
  have hW : W ⬝ᵥ W = 2*d := by
    dsimp [W,d]; simp only [add_dotProduct,dotProduct_add, self_dot, ha,hb,dotProduct_comm b a]
    ring
  change (z - ((z ⬝ᵥ W)/d) • W) ⬝ᵥ (w - ((w ⬝ᵥ W)/d) • W) = _
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hW,dotProduct_comm W w]
  field_simp
  ring

private theorem align_axis {a b : Vec} (hb : lengthSq b = 1)
    (hs : 0 ≤ a ⬝ᵥ b) : align a b b = -a := by
  have hd : 1+a ⬝ᵥ b ≠ 0 := by linarith
  have h : b ⬝ᵥ (a+b) = 1+a ⬝ᵥ b := by rw [dotProduct_add,self_dot,hb,dotProduct_comm b a,add_comm]
  simp [align,h,hd]

private theorem align_perp {a b z : Vec} (ha : lengthSq a = 1) (hb : lengthSq b = 1)
    (hs : 0 ≤ a ⬝ᵥ b) (hz : z ⬝ᵥ b = 0) : align a b z ⬝ᵥ a = 0 := by
  have h := align_dot ha hb hs z b
  simpa [align_axis hb hs,hz] using h

private theorem align_displacement {a b z : Vec} (ha : lengthSq a = 1) (hb : lengthSq b = 1)
    (hs : 0 ≤ a ⬝ᵥ b) (hz : lengthSq z = 1) (hzb : z ⬝ᵥ b = 0) :
    lengthSq (z - align a b z) ≤ 2*lengthSq (a ⨯₃ b) := by
  let d := 1+a ⬝ᵥ b
  have hd : 0 < d := by dsimp [d]; linarith
  have hW : (a+b) ⬝ᵥ (a+b) = 2*d := by
    dsimp [d]; simp only [add_dotProduct,dotProduct_add, self_dot, ha,hb,dotProduct_comm b a]
    ring
  have hdisp : lengthSq (z - align a b z) = 2*(z ⬝ᵥ a)^2/d := by
    simp only [align,sub_sub_cancel,lengthSq,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      hW]
    rw [dotProduct_add z,hzb,add_zero]
    change ((z ⬝ᵥ a)/d) * (((z ⬝ᵥ a)/d) * (2*d)) = _
    field_simp
  rw [hdisp,div_le_iff₀ hd]
  dsimp [d]
  nlinarith [sq_dot_perp ha hb hz hzb,mul_nonneg hs (lengthSq_nonneg (a ⨯₃ b))]

/-- Align an orthonormal sphere frame with a prescribed axis up to sign, with
uniform displacement control even when the base points become parallel. -/
theorem align_frame {a p v : Vec} (ha : lengthSq a = 1) (hp : lengthSq p = 1)
    (hv : lengthSq v = 1) (hpv : p ⬝ᵥ v = 0) :
    ∃ q w : Vec, lengthSq q = 1 ∧ lengthSq w = 1 ∧ q ⬝ᵥ w = 0 ∧
      q ⬝ᵥ a = 0 ∧ w ⬝ᵥ a = 0 ∧
      lengthSq (p-q) + lengthSq (v-w) ≤ 4*lengthSq (a ⨯₃ (p ⨯₃ v)) := by
  let B := p ⨯₃ v
  have hB : lengthSq B = 1 := by simp [B,lengthSq_cross,hp,hv,hpv]
  have hchoose : ∃ b : Vec, lengthSq b = 1 ∧ 0 ≤ a ⬝ᵥ b ∧ p ⬝ᵥ b = 0 ∧ v ⬝ᵥ b = 0 ∧
      lengthSq (a ⨯₃ b) = lengthSq (a ⨯₃ B) := by
    by_cases hs : 0 ≤ a ⬝ᵥ B
    · exact ⟨B,hB,hs,dot_self_cross _ _,dot_cross_self _ _,rfl⟩
    · refine ⟨-B,by simpa [lengthSq] using hB,by simpa using (le_of_not_ge hs),
        by simp [B],by simp [B],by rw [map_neg]; simp only [lengthSq,neg_dotProduct,dotProduct_neg,neg_neg]⟩
  obtain ⟨b,hb,hs,hpb,hvb,hab⟩ := hchoose
  refine ⟨align a b p,align a b v,(align_dot ha hb hs p p).trans hp,
    (align_dot ha hb hs v v).trans hv,(align_dot ha hb hs p v).trans hpv,
    align_perp ha hb hs hpb,align_perp ha hb hs hvb,?_⟩
  linarith [align_displacement ha hb hs hp hpb,align_displacement ha hb hs hv hvb]

private theorem lengthSq_neg (a : Vec) : lengthSq (-a) = lengthSq a := by
  simp only [lengthSq,neg_dotProduct,dotProduct_neg,neg_neg]

private theorem lengthSq_add_le (a b : Vec) :
    lengthSq (a+b) ≤ 2*(lengthSq a+lengthSq b) := by
  have h := lengthSq_nonneg (a-b)
  simp only [lengthSq,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,
    dotProduct_comm b a] at h ⊢
  linarith

private theorem lengthSq_four_le (a b c d : Vec) :
    lengthSq ((a+b)+(c+d)) ≤ 4*(lengthSq a+lengthSq b+lengthSq c+lengthSq d) := by
  linarith [lengthSq_add_le (a+b) (c+d),lengthSq_add_le a b,lengthSq_add_le c d]

private theorem dominant_commutator (a b c d : Vec) (ha : lengthSq a = 1)
    (hb : lengthSq b = 1) (hc : lengthSq c ≤ 1) :
    lengthSq (a ⨯₃ b) ≤ 4*(lengthSq ((a+d) ⨯₃ (c+b))+lengthSq c+2*lengthSq d) := by
  let M := (a+d) ⨯₃ (c+b)
  have hm : a ⨯₃ b = (M + -(a ⨯₃ c)) + (-(d ⨯₃ b) + -(d ⨯₃ c)) := by
    simp only [M,map_add,LinearMap.add_apply]; abel
  calc
    lengthSq (a ⨯₃ b) = _ := congrArg lengthSq hm
    _ ≤ _ := lengthSq_four_le _ _ _ _
    _ ≤ _ := by
      simp only [lengthSq_neg]
      have h₁ := cross_le a c
      have h₂ := cross_le d b
      have h₃ := cross_le d c
      rw [ha,one_mul] at h₁
      rw [hb,mul_one] at h₂
      have h₄ := mul_le_mul_of_nonneg_left hc (lengthSq_nonneg d)
      linarith [show lengthSq M = lengthSq ((a+d) ⨯₃ (c+b)) from rfl]

/-- The first-factor component of the first vector and the second-factor
component of the second vector are unit. Each of the other two components is
orthogonal to the dominant component in its own sphere. In this frame the
product curvature measures both off-diagonal components exactly. -/
theorem bracketEnergy_adapted {p : Total} {u s t v : Vec}
    (hu : lengthSq u = 1) (hv : lengthSq v = 1)
    (hut : u ⬝ᵥ t = 0) (hsv : s ⬝ᵥ v = 0) (r : ℝ) :
    bracketEnergy p (u,s) (t,v) r = lengthSq t + lengthSq s +
      r*lengthSq (momentum p (u,s) ⨯₃ momentum p (t,v)) := by
  change lengthSq (u ⨯₃ t) + lengthSq (s ⨯₃ v) + r*lengthSq _ = _
  simp [lengthSq_cross u t,lengthSq_cross s v,hu,hv,hut,hsv]

/-- For adapted frames with first-factor off-diagonal component of length at most one,
there is a unit, split, zero-energy frame nearby. Its squared displacement,
including the base point, is at most a constant times the original bracket
energy. This is uniform over the diagonal and antidiagonal. -/
theorem exists_close_zero_frame {p : Total} {u s t v : Vec}
    (hp₁ : lengthSq p.1 = 1) (hp₂ : lengthSq p.2 = 1)
    (hu : lengthSq u = 1) (hv : lengthSq v = 1)
    (htu : tangent p (u,s)) (htv : tangent p (t,v))
    (hut : u ⬝ᵥ t = 0) (hsv : s ⬝ᵥ v = 0) (ht : lengthSq t ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ q w : Vec, lengthSq q = 1 ∧ lengthSq w = 1 ∧ q ⬝ᵥ w = 0 ∧
      bracketEnergy (p.1,q) (u,0) (0,w) r = 0 ∧
      lengthSq (p.2-q) + lengthSq s + lengthSq t + lengthSq (v-w) ≤
        max 33 (16/r) * bracketEnergy p (u,s) (t,v) r := by
  let A := p.1 ⨯₃ u
  let B := p.2 ⨯₃ v
  let C := p.1 ⨯₃ t
  let D := p.2 ⨯₃ s
  have hA : lengthSq A = 1 := by simp [A,lengthSq_cross,hp₁,hu,htu.1]
  have hB : lengthSq B = 1 := by simp [B,lengthSq_cross,hp₂,hv,htv.2]
  have hC : lengthSq C = lengthSq t := by simp [C,lengthSq_cross,hp₁,htv.1]
  have hD : lengthSq D = lengthSq s := by simp [D,lengthSq_cross,hp₂,htu.2]
  have hM := dominant_commutator A B C D hA hB (hC ▸ ht)
  change lengthSq (A ⨯₃ B) ≤ 4*(lengthSq (momentum p (u,s) ⨯₃ momentum p (t,v))+
    lengthSq C+2*lengthSq D) at hM
  rw [hC,hD] at hM
  obtain ⟨q,w,hq,hw,hqw,hqa,hwa,hdis⟩ := align_frame hA hp₂ hv htv.2
  refine ⟨q,w,hq,hw,hqw,?_,?_⟩
  · have hZ : A ⨯₃ (q ⨯₃ w) = 0 := by
      simp [cross_cross_eq_smul_sub_smul',dotProduct_comm A w,hwa,hqa]
    have hm₁ : momentum (p.1,q) (u,0) = A := by simp [momentum,A]
    have hm₂ : momentum (p.1,q) (0,w) = q ⨯₃ w := by simp [momentum]
    simp [bracketEnergy,hm₁,hm₂,hZ]
  · change _ ≤ 4*lengthSq (A ⨯₃ B) at hdis
    rw [bracketEnergy_adapted hu hv hut hsv]
    let K := max 33 (16/r)
    have hk₁ : 33 ≤ K := le_max_left _ _
    have hk₂ : 16 ≤ K*r := (div_le_iff₀ hr).mp (le_max_right _ _)
    have hn := lengthSq_nonneg t
    have hc₁ := mul_le_mul_of_nonneg_right hk₁ (add_nonneg hn (lengthSq_nonneg s))
    have hc₂ := mul_le_mul_of_nonneg_right hk₂
      (lengthSq_nonneg (momentum p (u,s) ⨯₃ momentum p (t,v)))
    change _ ≤ K * _
    linarith

end Petersen.Background
