import Petersen.LatitudeGauge

/-! # Recovering the latitude graph from a tangent two-plane -/

noncomputable section
open Matrix Submodule Filter Topology
open scoped Matrix ContDiff
namespace Petersen.Background.LatitudeSlice

theorem tangent_coordinates {p a v : Vec} (hp : lengthSq p = 1) (ha : lengthSq a = 1)
    (hpa : p ⬝ᵥ a = 0) (hpv : p ⬝ᵥ v = 0) :
    v = (v ⬝ᵥ a) • a + (v ⬝ᵥ (p ⨯₃ a)) • (p ⨯₃ a) := by
  let b := p ⨯₃ a
  have hp' : p ⬝ᵥ p = 1 := hp
  have ha' : a ⬝ᵥ a = 1 := ha
  have hab : a ⨯₃ b = p := by simp [b,cross_cross_eq_smul_sub_smul',ha',hpa]
  have hpb : p ⨯₃ b = -a := by simp [b,cross_cross_eq_smul_sub_smul',hp',hpa]
  calc v = p ⨯₃ (v ⨯₃ p) := by simp [cross_cross_eq_smul_sub_smul',hp',dotProduct_comm v p,hpv]
       _ = p ⨯₃ ((v ⬝ᵥ b) • a - (v ⬝ᵥ a) • b) := by
         apply congrArg (fun z : Vec => p ⨯₃ z)
         calc v ⨯₃ p = v ⨯₃ (a ⨯₃ b) := congrArg _ hab.symm
              _ = _ := by rw [cross_cross_eq_smul_sub_smul']; rw [dotProduct_comm a v]
       _ = _ := by simp only [map_sub,map_smul,hpb,smul_neg,sub_neg_eq_add]; exact add_comm _ _

private theorem tangent_combination {p x y : Total} (hx : tangent p x) (hy : tangent p y)
    (a b d : ℝ) : tangent p (d • (a • x-b • y)) := by
  simp [tangent, dotProduct_smul,dotProduct_sub,hx.1,hx.2,hy.1,hy.2]

/-- Normalizing the graph basis preserves the plane it spans. -/
theorem graph_span (f : FrameData) (a₁ a₂ : Vec) (hd : longitudinalDet f a₁ a₂ ≠ 0) :
    span ℝ {graphFirst f a₁ a₂,graphSecond f a₁ a₂} = span ℝ {f.2.1,f.2.2} := by
  let a := f.2.1.1 ⬝ᵥ a₁
  let b := f.2.2.1 ⬝ᵥ a₁
  let c := f.2.1.2 ⬝ᵥ a₂
  let d := f.2.2.2 ⬝ᵥ a₂
  let X := graphFirst f a₁ a₂
  let Y := graphSecond f a₁ a₂
  let D := longitudinalDet f a₁ a₂
  have hD : D ≠ 0 := hd
  have hx : X = D⁻¹ • (d • f.2.1-c • f.2.2) := rfl
  have hy : Y = D⁻¹ • (a • f.2.2-b • f.2.1) := rfl
  have h₁ : a • X+c • Y = f.2.1 := by
    rw [hx,hy,smul_smul,smul_smul,smul_sub,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul]
    have he : a*D⁻¹*d-c*D⁻¹*b = 1 := by field_simp; dsimp [D,longitudinalDet,a,b,c,d]; ring
    linear_combination (norm := module) he • f.2.1
  have h₂ : b • X+d • Y = f.2.2 := by
    rw [hx,hy,smul_smul,smul_smul,smul_sub,smul_sub,smul_smul,smul_smul,smul_smul,smul_smul]
    have he : d*D⁻¹*a-b*D⁻¹*c = 1 := by field_simp; dsimp [D,longitudinalDet,a,b,c,d]; ring
    linear_combination (norm := module) he • f.2.2
  let S := span ℝ {f.2.1,f.2.2}
  have hX : f.2.1 ∈ S := subset_span (by simp)
  have hY : f.2.2 ∈ S := subset_span (by simp)
  apply le_antisymm <;> apply span_le.mpr
  · rintro x (rfl|hx')
    · exact S.smul_mem _ (S.sub_mem (S.smul_mem _ hX) (S.smul_mem _ hY))
    · rw [Set.mem_singleton_iff.mp hx']
      exact S.smul_mem _ (S.sub_mem (S.smul_mem _ hY) (S.smul_mem _ hX))
  · rintro x (rfl|hx')
    · exact mem_span_pair.mpr ⟨a,c,h₁⟩
    · rw [Set.mem_singleton_iff.mp hx']
      exact mem_span_pair.mpr ⟨b,d,h₂⟩

/-- The three latitude components of a basis normalized by its longitudinal projections. -/
def graphSlopes (f : FrameData) (b a₂ : Vec) : Fin 3 → ℝ :=
  let a₁ := b ⨯₃ f.1.1
  let n₂ := f.1.2 ⨯₃ a₂
  ![(graphSecond f a₁ a₂).1 ⬝ᵥ b,(graphFirst f a₁ a₂).2 ⬝ᵥ n₂,(graphSecond f a₁ a₂).2 ⬝ᵥ n₂]

/-- Tangent vectors in the gauge selected by the implicit equation are
exactly the three-parameter plane graph used in the bracket energy bound. -/
theorem graph_frame_explicit {f : FrameData} {b : Vec} {k : ℝ}
    (h₁ : lengthSq f.1.1 = 1) (h₂ : lengthSq f.1.2 = 1) (hb : lengthSq b = 1)
    (hper : f.1.1 ⬝ᵥ b = 0)
    (hx : tangent f.1 f.2.1) (hy : tangent f.1 f.2.2)
    (he : gaugeResidual f b = 0)
    (ha₂ : lengthSq (k • (b ⨯₃ f.1.2)) = 1)
    (hd : longitudinalDet f (b ⨯₃ f.1.1) (k • (b ⨯₃ f.1.2)) ≠ 0) :
    let a₁ := b ⨯₃ f.1.1
    let a₂ := k • (b ⨯₃ f.1.2)
    let n₂ := f.1.2 ⨯₃ a₂
    let j := graphSlopes f b a₂
    span ℝ {f.2.1,f.2.2} = span ℝ {(a₁,j 1 • n₂),(j 0 • b,a₂+j 2 • n₂)} := by
  let a₁ := b ⨯₃ f.1.1
  let a₂ := k • (b ⨯₃ f.1.2)
  let n₂ := f.1.2 ⨯₃ a₂
  let X := graphFirst f a₁ a₂
  let Y := graphSecond f a₁ a₂
  have hX : tangent f.1 X := tangent_combination hx hy _ _ _
  have hY : tangent f.1 Y := tangent_combination hy hx _ _ _
  obtain ⟨hA,hB,hC,hD⟩ := graph_coordinates f a₁ a₂ hd
  have hE : X.1 ⬝ᵥ b = 0 := (dotProduct_comm ..).trans (graphFirst_latitude f b a₁ k he)
  have hnorm : lengthSq a₁ = 1 := by rw [lengthSq_cross,hb,h₁,dotProduct_comm b _,hper]; norm_num
  have hor₁ : f.1.1 ⬝ᵥ a₁ = 0 := dot_cross_self _ _
  have hor₂ : f.1.2 ⬝ᵥ a₂ = 0 := by simp [a₂,dotProduct_smul]
  have hv : f.1.1 ⨯₃ a₁ = b := by simp [a₁,cross_cross_eq_smul_sub_smul',show f.1.1 ⬝ᵥ f.1.1 = 1 from h₁,dotProduct_comm b f.1.1,hper]
  have hX₁ := tangent_coordinates h₁ hnorm hor₁ hX.1
  have hX₂ := tangent_coordinates h₂ ha₂ hor₂ hX.2
  have hY₁ := tangent_coordinates h₁ hnorm hor₁ hY.1
  have hY₂ := tangent_coordinates h₂ ha₂ hor₂ hY.2
  change X.1 ⬝ᵥ a₁ = 1 at hA
  change X.2 ⬝ᵥ a₂ = 0 at hB
  change Y.1 ⬝ᵥ a₁ = 0 at hC
  change Y.2 ⬝ᵥ a₂ = 1 at hD
  rw [hv,hA,hE] at hX₁
  rw [hv,hC] at hY₁
  rw [hB] at hX₂
  rw [hD] at hY₂
  rw [← graph_span f a₁ a₂ hd]
  have hX' : X = (a₁,(X.2 ⬝ᵥ n₂) • n₂) := Prod.ext (by simpa using hX₁) (by simpa only [zero_smul,zero_add] using hX₂)
  have hY' : Y = ((Y.1 ⬝ᵥ b) • b,a₂+(Y.2 ⬝ᵥ n₂) • n₂) := Prod.ext (by simpa using hY₁) (by simpa only [one_smul] using hY₂)
  exact congrArg₂ (fun x y : Total => span ℝ {x,y}) hX' hY'

/-- Tangent vectors in the gauge selected by the implicit equation are
exactly the three-parameter plane graph used in the bracket energy bound. -/
theorem graph_frame {f : FrameData} {b : Vec} {k : ℝ}
    (h₁ : lengthSq f.1.1 = 1) (h₂ : lengthSq f.1.2 = 1) (hb : lengthSq b = 1)
    (hper : f.1.1 ⬝ᵥ b = 0)
    (hx : tangent f.1 f.2.1) (hy : tangent f.1 f.2.2)
    (he : gaugeResidual f b = 0)
    (ha₂ : lengthSq (k • (b ⨯₃ f.1.2)) = 1)
    (hd : longitudinalDet f (b ⨯₃ f.1.1) (k • (b ⨯₃ f.1.2)) ≠ 0) :
    let a₁ := b ⨯₃ f.1.1
    let a₂ := k • (b ⨯₃ f.1.2)
    let n₂ := f.1.2 ⨯₃ a₂
    ∃ u v w : ℝ, span ℝ {f.2.1,f.2.2} = span ℝ {(a₁,v • n₂),(u • b,a₂+w • n₂)} := by
  exact ⟨_,_,_,graph_frame_explicit h₁ h₂ hb hper hx hy he ha₂ hd⟩

end Petersen.Background.LatitudeSlice
