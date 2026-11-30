import Petersen.Torus
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # The algebraic zero-plane locus

A two-plane annihilates the product-round curvature and the
Lie-bracket-of-momenta term exactly when it is tangent to a product
of two great circles with the same normal. This statement applies at
the diagonal and antidiagonal too.
-/

noncomputable section
namespace Petersen.Background
open Matrix Submodule Module
open scoped Matrix

/-- The angular plane of the product of great circles with normal b. -/
def angularPlane (p : Total) (b : Vec) : Submodule ℝ Total :=
  (ℝ ∙ (b ⨯₃ p.1)).prod (ℝ ∙ (b ⨯₃ p.2))

/-- The algebraic vanishing conditions for the product curvature and the
commutator of the two momenta, in round coordinates. -/
def vanishingBrackets (p : Total) (P : Submodule ℝ Total) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x.1 ⨯₃ y.1 = 0 ∧ x.2 ⨯₃ y.2 = 0 ∧
    momentum p x ⨯₃ momentum p y = 0

private theorem parallel_of_cross_zero {u v : Vec} (hu : u ≠ 0) (h : u ⨯₃ v = 0) :
    ∃ a : ℝ, a • u = v := by
  by_contra! hn
  have hi := (LinearIndependent.pair_iff' hu).2 hn
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr hi) h

private theorem line_of_zero_cross (U : Submodule ℝ Vec) (h : ∀ u ∈ U, ∀ v ∈ U, u ⨯₃ v = 0) :
    ∃ u : Vec, U = ℝ ∙ u := by
  by_cases hU : U = ⊥
  · exact ⟨0,by simp [hU]⟩
  obtain ⟨u,hu,hne⟩ := U.exists_mem_ne_zero_of_ne_bot hU
  exact ⟨u,le_antisymm (fun v hv => mem_span_singleton.mpr
    (parallel_of_cross_zero hne (h u hu v hv))) ((span_singleton_le_iff_mem _ _).2 hu)⟩

private def prodFactors (U V : Submodule ℝ Vec) : U.prod V ≃ₗ[ℝ] U × V where
  toFun x := (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
  invFun x := ⟨(x.1,x.2),x.1.property,x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem line_rank_le (u : Vec) : finrank ℝ (ℝ ∙ u) ≤ 1 := by
  by_cases h : u = 0
  · subst u; rw [Submodule.span_zero_singleton,finrank_bot]; decide
  · exact (finrank_span_singleton h).le

private theorem plane_factors (p : Total) (P : Submodule ℝ Total) (hP : finrank ℝ P = 2)
    (hz : vanishingBrackets p P) :
    ∃ u v : Vec, u ≠ 0 ∧ v ≠ 0 ∧ P = (ℝ ∙ u).prod (ℝ ∙ v) := by
  let U := P.map (LinearMap.fst ℝ Vec Vec)
  let V := P.map (LinearMap.snd ℝ Vec Vec)
  obtain ⟨u,hu⟩ := line_of_zero_cross U (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (hz x hx y hy).1)
  obtain ⟨v,hv⟩ := line_of_zero_cross V (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (hz x hx y hy).2.1)
  have hle : P ≤ U.prod V := fun x hx => ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
  have hrank := (prodFactors U V).finrank_eq
  change finrank ℝ (U.prod V) = finrank ℝ (U × V) at hrank
  rw [Module.finrank_prod] at hrank
  have hU : finrank ℝ U ≤ 1 := hu ▸ line_rank_le u
  have hV : finrank ℝ V ≤ 1 := hv ▸ line_rank_le v
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [hrank,hP]; omega)
  have hdim := congrArg (fun S : Submodule ℝ Total => finrank ℝ S) heq
  change finrank ℝ P = finrank ℝ (U.prod V) at hdim
  have hdu : finrank ℝ U = 1 := by omega
  have hdv : finrank ℝ V = 1 := by omega
  refine ⟨u,v,?_,?_,by simpa [hu,hv] using heq⟩
  · intro h; rw [hu,h,Submodule.span_zero_singleton,finrank_bot] at hdu; omega
  · intro h; rw [hv,h,Submodule.span_zero_singleton,finrank_bot] at hdv; omega

private theorem angularPlane_scale (p : Total) {r : ℝ} (hr : r ≠ 0) (b : Vec) :
    angularPlane p (r • b) = angularPlane p b := by
  simp only [angularPlane, map_smul,LinearMap.smul_apply,span_singleton_smul_eq hr.isUnit]

private theorem axis_of_factors {p : Total} (hp₁ : p.1 ⬝ᵥ p.1 = 1) (hp₂ : p.2 ⬝ᵥ p.2 = 1)
    {u v : Vec} (hu : u ≠ 0) (hv : v ≠ 0) (htu : p.1 ⬝ᵥ u = 0) (htv : p.2 ⬝ᵥ v = 0)
    (hc : (p.1 ⨯₃ u) ⨯₃ (p.2 ⨯₃ v) = 0) :
    ∃ b, Equatorial p b ∧ (ℝ ∙ u).prod (ℝ ∙ v) = angularPlane p b := by
  let A := p.1 ⨯₃ u
  let B := p.2 ⨯₃ v
  have hu' : A ⨯₃ p.1 = u := by
    simp [A,cross_cross_eq_smul_sub_smul,hp₁,dotProduct_comm u p.1,htu]
  have hv' : B ⨯₃ p.2 = v := by
    simp [B,cross_cross_eq_smul_sub_smul,hp₂,dotProduct_comm v p.2,htv]
  have hA : A ≠ 0 := by intro hz; apply hu; rw [← hu',hz]; simp
  have hB : B ≠ 0 := by intro hz; apply hv; rw [← hv',hz]; simp
  obtain ⟨r,hr⟩ := parallel_of_cross_zero hA hc
  change r • A = B at hr
  have hr' : r ≠ 0 := by intro hz; apply hB; rw [← hr,hz,zero_smul]
  have hBperp : p.2 ⬝ᵥ A = 0 := by
    have h0 : p.2 ⬝ᵥ B = 0 := dot_self_cross _ _
    rw [← hr,dotProduct_smul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hr'
  let s := Real.sqrt (A ⬝ᵥ A)
  have hAA : 0 < A ⬝ᵥ A := lt_of_le_of_ne
    (Finset.sum_nonneg (fun i _ => mul_self_nonneg (A i))) (Ne.symm (mt dotProduct_self_eq_zero.mp hA))
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hAA).ne'
  refine ⟨s⁻¹ • A, ⟨?_,hp₁,hp₂,?_,?_⟩,?_⟩
  · rw [smul_dotProduct,dotProduct_smul]
    change s⁻¹ * (s⁻¹ * (A ⬝ᵥ A)) = 1
    rw [← Real.sq_sqrt hAA.le]
    change s⁻¹ * (s⁻¹ * s^2) = 1
    field_simp
  · simp [A,dotProduct_smul]
  · simp [dotProduct_smul,hBperp]
  · rw [angularPlane_scale p (inv_ne_zero hs),angularPlane,hu',← hv',← hr]
    simp only [map_smul, LinearMap.smul_apply, span_singleton_smul_eq hr'.isUnit]

theorem vanishingBrackets_iff_angularPlane {p : Total}
    (hp₁ : p.1 ⬝ᵥ p.1 = 1) (hp₂ : p.2 ⬝ᵥ p.2 = 1)
    (P : Submodule ℝ Total) (hP : finrank ℝ P = 2) (ht : ∀ x ∈ P, tangent p x) :
    vanishingBrackets p P ↔ ∃ b : Vec, Equatorial p b ∧ P = angularPlane p b := by
  constructor
  · intro hz
    obtain ⟨u,v,hu,hv,heq⟩ := plane_factors p P hP hz
    have h₁ : (u,0) ∈ P := heq ▸ ⟨mem_span_singleton_self _, zero_mem _⟩
    have h₂ : (0,v) ∈ P := heq ▸ ⟨zero_mem _,mem_span_singleton_self _⟩
    have hc := (hz _ h₁ _ h₂).2.2
    simp only [momentum, LinearMap.coprod_apply, map_zero, add_zero,zero_add] at hc
    obtain ⟨b,hb,h⟩ := axis_of_factors hp₁ hp₂ hu hv (ht _ h₁).1 (ht _ h₂).2 hc
    exact ⟨b,hb,heq.trans h⟩
  · rintro ⟨b,hb,rfl⟩ x hx y hy
    obtain ⟨a,ha⟩ := mem_span_singleton.mp hx.1
    obtain ⟨c,hc⟩ := mem_span_singleton.mp hx.2
    obtain ⟨d,hd⟩ := mem_span_singleton.mp hy.1
    obtain ⟨e,he⟩ := mem_span_singleton.mp hy.2
    have hX : x = angular p b a c := Prod.ext ha.symm hc.symm
    have hY : y = angular p b d e := Prod.ext hd.symm he.symm
    rw [hX,hY,angular_momentum hb,angular_momentum hb]
    simp [angular]


private theorem cross_of_combinations (L : Total →ₗ[ℝ] Vec) (x y : Total)
    (h : L x ⨯₃ L y = 0) (a b c d : ℝ) :
    L (a • x + b • y) ⨯₃ L (c • x + d • y) = 0 := by
  have hr : L y ⨯₃ L x = 0 := by rw [← cross_anticomm,h,neg_zero]
  simp [map_add, map_smul, h,hr,LinearMap.add_apply,LinearMap.smul_apply]

/-- The three tests for an arbitrary plane can all be performed on one spanning pair. -/
theorem brackets_on_span_iff (p x y : Total) :
    vanishingBrackets p (span ℝ {x,y}) ↔
      x.1 ⨯₃ y.1 = 0 ∧ x.2 ⨯₃ y.2 = 0 ∧ momentum p x ⨯₃ momentum p y = 0 := by
  constructor
  · exact fun h => h x (subset_span (by simp)) y (subset_span (by simp))
  · rintro ⟨h₁,h₂,h₃⟩ u hu v hv
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hu
    obtain ⟨c,d,rfl⟩ := mem_span_pair.mp hv
    exact ⟨cross_of_combinations (LinearMap.fst ℝ Vec Vec) x y h₁ a b c d,
      cross_of_combinations (LinearMap.snd ℝ Vec Vec) x y h₂ a b c d,
      cross_of_combinations (momentum p) x y h₃ a b c d⟩

/-- Scalar sum of the two round curvature numerators and the weighted Lie-bracket square. -/
def bracketEnergy (p x y : Total) (r : ℝ) : ℝ :=
  let A := x.1 ⨯₃ y.1
  let B := x.2 ⨯₃ y.2
  let C := momentum p x ⨯₃ momentum p y
  A ⬝ᵥ A + B ⬝ᵥ B + r * (C ⬝ᵥ C)

private theorem nonneg_square (v : Vec) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem bracketEnergy_zero_iff (p x y : Total) {r : ℝ} (hr : 0 < r) :
    bracketEnergy p x y r = 0 ↔ vanishingBrackets p (span ℝ {x,y}) := by
  rw [brackets_on_span_iff]
  constructor
  · intro heq
    unfold bracketEnergy at heq
    dsimp only at heq
    have ha := nonneg_square (x.1 ⨯₃ y.1)
    have hb := nonneg_square (x.2 ⨯₃ y.2)
    have hc := nonneg_square (momentum p x ⨯₃ momentum p y)
    have hrc := mul_nonneg hr.le hc
    exact ⟨dotProduct_self_eq_zero.mp (by linarith), dotProduct_self_eq_zero.mp (by linarith),
      dotProduct_self_eq_zero.mp ((mul_eq_zero.mp (show r * _ = 0 by linarith)).resolve_left hr.ne')⟩
  · rintro ⟨h₁,h₂,h₃⟩
    simp [bracketEnergy,h₁,h₂,h₃]

/-- Frame version of the classification, with both round tangency equations. -/
theorem bracketEnergy_zero_iff_angular (p x y : Total) (hp₁ : p.1 ⬝ᵥ p.1 = 1)
    (hp₂ : p.2 ⬝ᵥ p.2 = 1) (hx : tangent p x) (hy : tangent p y)
    (hi : LinearIndependent ℝ ![x,y]) {r : ℝ} (hr : 0 < r) :
    bracketEnergy p x y r = 0 ↔ ∃ b, Equatorial p b ∧ span ℝ {x,y} = angularPlane p b := by
  apply (bracketEnergy_zero_iff p x y hr).trans
  apply vanishingBrackets_iff_angularPlane hp₁ hp₂
  · have hset : Set.range ![x,y] = {x,y} := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩; fin_cases i <;> simp
      · rintro (rfl|hz)
        · exact ⟨0,rfl⟩
        · exact ⟨1, (Set.mem_singleton_iff.mp hz).symm⟩
    rw [← hset]
    exact (finrank_span_eq_card hi).trans (Fintype.card_fin 2)
  · intro v hv
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hv
    exact ⟨by simp [dotProduct_add,dotProduct_smul,hx.1,hy.1],
      by simp [dotProduct_add,dotProduct_smul,hx.2,hy.2]⟩


theorem mem_angularPlane {p : Total} {b : Vec} {x : Total} :
    x ∈ angularPlane p b ↔ ∃ a c : ℝ, angular p b a c = x := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := mem_span_singleton.mp h.1
    obtain ⟨c,hc⟩ := mem_span_singleton.mp h.2
    exact ⟨a,c,Prod.ext ha hc⟩
  · rintro ⟨a,c,rfl⟩
    exact ⟨mem_span_singleton.mpr ⟨a,rfl⟩,mem_span_singleton.mpr ⟨c,rfl⟩⟩

/-- In angular coordinates the deformation adds the same velocity to both factors. -/
theorem angular_cometric {p : Total} {b : Vec} (h : Equatorial p b) (t a c : ℝ) :
    cometricHalf p t (angular p b a c) =
      angular p b (a+t*(a+c)) (c+t*(a+c)) := by
  change angular p b a c + t • rotation p (momentum p (angular p b a c)) = _
  rw [angular_momentum h,map_smul]
  ext <;> simp [rotation,angular,add_smul,smul_smul] <;> ring

/-- The round and Cheeger identifications preserve the angular two-plane,
including at points over equal or antipodal sphere factors. -/
theorem map_cometric_angularPlane {p : Total} {b : Vec} (h : Equatorial p b) {t : ℝ}
    (ht : 0 < t) : (angularPlane p b).map (cometricEquiv p ht).toLinearMap = angularPlane p b := by
  apply Submodule.eq_of_le_of_finrank_eq _ ((cometricEquiv p ht).finrank_map_eq _)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,c,rfl⟩ := mem_angularPlane.mp hx
  exact mem_angularPlane.mpr ⟨_,_,(angular_cometric h t a c).symm⟩


/-- Recover the projective axis from any vector of the plane with nonzero
first component. This works even when the two sphere points coincide. -/
theorem axis_line_of_first_component {p : Total} {b : Vec} (h : Equatorial p b) {x : Total}
    (hx : x ∈ angularPlane p b) (hn : x.1 ≠ 0) :
    ℝ ∙ (p.1 ⨯₃ x.1) = ℝ ∙ b := by
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hx.1
  have hn' : a ≠ 0 := by intro hz; exact hn (ha ▸ (by simp [hz]))
  rw [← ha, map_smul, cross_cross_eq_smul_sub_smul',h.first_unit,dotProduct_comm b p.1,h.first_perp,one_smul,
    zero_smul,sub_zero,span_singleton_smul_eq hn'.isUnit]

/-- The normal to a given angular plane is unique up to the antipodal map. -/
theorem angularPlane_eq_iff {p : Total} {b c : Vec} (hb : Equatorial p b) (hc : Equatorial p c) :
    angularPlane p b = angularPlane p c ↔ b = c ∨ b = -c := by
  constructor
  · intro heq
    have hbc : (b ⨯₃ p.1, (0:Vec)) ∈ angularPlane p c := by
      rw [← heq]
      exact ⟨mem_span_singleton_self _,zero_mem _⟩
    obtain ⟨r,hr⟩ := mem_span_singleton.mp hbc.1
    have haxis := congrArg (crossProduct p.1) hr
    change p.1 ⨯₃ (r • (c ⨯₃ p.1)) = p.1 ⨯₃ (b ⨯₃ p.1) at haxis
    simp only [map_smul,cross_cross_eq_smul_sub_smul',hb.first_unit,dotProduct_comm b p.1,dotProduct_comm c p.1,hb.first_perp,
      hc.first_perp,one_smul,zero_smul,sub_zero] at haxis
    have hrSq := hb.axis_unit
    rw [← haxis,smul_dotProduct,dotProduct_smul,hc.axis_unit] at hrSq
    change r * (r*1) = 1 at hrSq
    have hr' : r = 1 ∨ r = -1 := by
      exact (mul_eq_zero.mp (show (r-1)*(r+1) = 0 by nlinarith)).imp
        (fun h => by linarith) (fun h => by linarith)
    rcases hr' with rfl|rfl
    · exact Or.inl (by simpa using haxis.symm)
    · exact Or.inr (by simpa using haxis.symm)
  · rintro (rfl|h)
    · rfl
    · rw [h, ← neg_one_smul ℝ c]
      exact angularPlane_scale _ (by norm_num) _

/-- Away from parallel sphere factors the axis is already determined by the
base point. At a parallel pair the preceding recovery from the plane applies. -/
theorem axis_line_of_nonparallel_points {p : Total} {b : Vec} (h : Equatorial p b)
    (hn : p.1 ⨯₃ p.2 ≠ 0) :
    ℝ ∙ (p.1 ⨯₃ p.2) = ℝ ∙ b := by
  have hz : (p.1 ⨯₃ p.2) ⨯₃ b = 0 := by
    simp [cross_cross_eq_smul_sub_smul,h.first_perp,h.second_perp]
  obtain ⟨s,hs⟩ := parallel_of_cross_zero hn hz
  have hb : b ≠ 0 := by intro H; simpa [H] using h.axis_unit
  have hs' : s ≠ 0 := by intro H; exact hb (hs ▸ (by simp [H]))
  rw [← hs,span_singleton_smul_eq hs'.isUnit]

end Petersen.Background
