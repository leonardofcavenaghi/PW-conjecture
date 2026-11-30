import Petersen.RoundFrameEstimate

/-! # Chordal control of the zero locus in the ambient Grassmannian

An orthonormal pair represents its plane by its orthogonal projector. Its
quadratic form on any unit probe is well defined independently of the choice of
basis. The estimate below controls its discrepancy from a zero plane uniformly
over the probe.
-/

noncomputable section
namespace Petersen.Background
open Matrix
open scoped Matrix

/-- Quadratic form of the orthogonal projector onto an orthonormal pair. -/
def projectionForm (x y z : Total) : ℝ := (round x z)^2 + (round y z)^2

private theorem round_self_nonneg (x : Total) : 0 ≤ round x x :=
  add_nonneg (lengthSq_nonneg _) (lengthSq_nonneg _)

private theorem round_sub (x y z : Total) : round (x-y) z = round x z-round y z := by
  simp only [round,Prod.fst_sub,Prod.snd_sub,sub_dotProduct]
  ring

private theorem round_smul (a : ℝ) (x y : Total) : round (a • x) y = a*round x y := by
  change (a • x.1) ⬝ᵥ y.1 + (a • x.2) ⬝ᵥ y.2 = _
  simp only [round,smul_dotProduct,smul_eq_mul]
  ring

private theorem round_add (x y z : Total) : round (x+y) z = round x z+round y z := by
  simp only [round,Prod.fst_add,Prod.snd_add,add_dotProduct]; ring

private theorem round_probe_sq (x z : Total) (hz : round z z = 1) :
    (round x z)^2 ≤ round x x := by
  let a := round x z
  have h := round_self_nonneg (x-a • z)
  rw [round_sub,round_smul,round_comm x,round_comm z,round_sub,round_sub,round_smul,round_smul,
    round_comm z x,hz] at h
  dsimp only [a] at h
  nlinarith only [h]

theorem rotated_projectionForm (a b : ℝ) (hab : a^2+b^2=1) (x y z : Total) :
    projectionForm (frameCombination a b x y) (frameCombination (-b) a x y) z =
      projectionForm x y z := by
  simp only [projectionForm,frameCombination,round_add,round_smul]
  linear_combination ((round x z)^2+(round y z)^2)*hab

private theorem one_projection_displacement (x u z : Total) (hx : round x x = 1)
    (hu : round u u = 1) (hz : round z z = 1) :
    ((round x z)^2-(round u z)^2)^2 ≤ 4*round (x-u) (x-u) := by
  have h₁ := round_probe_sq x z hz
  have h₂ := round_probe_sq u z hz
  rw [hx] at h₁
  rw [hu] at h₂
  have hsum : (round x z+round u z)^2 ≤ 4 := by nlinarith only [h₁,h₂,sq_nonneg (round x z-round u z)]
  have hd := round_probe_sq (x-u) z hz
  rw [round_sub] at hd
  calc
    _ = (round x z-round u z)^2*(round x z+round u z)^2 := by ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hsum (sq_nonneg (round x z-round u z)),hd]

theorem projectionForm_displacement (x y u v z : Total) (hx : round x x = 1)
    (hy : round y y = 1) (hu : round u u = 1) (hv : round v v = 1) (hz : round z z = 1) :
    (projectionForm x y z - projectionForm u v z)^2 ≤
      8*(round (x-u) (x-u)+round (y-v) (y-v)) := by
  unfold projectionForm
  nlinarith only [one_projection_displacement x u z hx hu hz,one_projection_displacement y v z hy hv hz,
    sq_nonneg (((round x z)^2-(round u z)^2)-((round y z)^2-(round v z)^2))]

/-- The vector-valued orthogonal projection determined by an orthonormal pair. -/
def frameProjection (x y z : Total) : Total := round x z • x + round y z • y

theorem frameProjection_mem (x y z : Total) :
    frameProjection x y z ∈ Submodule.span ℝ {x,y} :=
  Submodule.mem_span_pair.mpr ⟨_,_,rfl⟩

theorem frameProjection_residual {x y : Total} (hx : round x x = 1)
    (hy : round y y = 1) (hxy : round x y = 0) (z w : Total)
    (hw : w ∈ Submodule.span ℝ {x,y}) : round w (z-frameProjection x y z) = 0 := by
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hw
  rw [round_add,round_smul,round_smul,round_comm x, round_comm y (z-frameProjection x y z),
    round_sub,round_sub]
  simp only [frameProjection,round_add,round_smul,round_comm y x,hx,hy,hxy,mul_one,mul_zero,
    add_zero,zero_add,round_comm z x,round_comm z y,sub_self,zero_add]

/-- Frames spanning the same submodule give exactly the same projector. -/
theorem frameProjection_eq {x y u v : Total} (hx : round x x = 1) (hy : round y y = 1)
    (hxy : round x y = 0) (hu : round u u = 1) (hv : round v v = 1) (huv : round u v = 0)
    (hplane : Submodule.span ℝ {x,y} = Submodule.span ℝ {u,v}) (z : Total) :
    frameProjection x y z = frameProjection u v z := by
  let X := frameProjection x y z
  let U := frameProjection u v z
  have hX : X ∈ Submodule.span ℝ {x,y} := frameProjection_mem _ _ _
  have hU : U ∈ Submodule.span ℝ {x,y} := hplane ▸ frameProjection_mem _ _ _
  have hm := Submodule.sub_mem _ hX hU
  have h₁ := frameProjection_residual hx hy hxy z (X-U) hm
  have h₂ := frameProjection_residual hu hv huv z (X-U) (hplane ▸ hm)
  change round (X-U) (z-X) = 0 at h₁
  change round (X-U) (z-U) = 0 at h₂
  rw [round_comm,round_sub] at h₁ h₂
  have hself : round (X-U) (X-U) = 0 := by rw [round_sub]; linarith only [h₁,h₂]
  change lengthSq (X-U).1 + lengthSq (X-U).2 = 0 at hself
  have hf : (X-U).1 = 0 := dotProduct_self_eq_zero.mp (show lengthSq _ = 0 by
    linarith only [hself,lengthSq_nonneg (X-U).1,lengthSq_nonneg (X-U).2])
  have hs : (X-U).2 = 0 := dotProduct_self_eq_zero.mp (show lengthSq _ = 0 by
    linarith only [hself,lengthSq_nonneg (X-U).1,lengthSq_nonneg (X-U).2])
  exact sub_eq_zero.mp (Prod.ext hf hs)

/-- The scalar probe of the plane is independent of every choice of orthonormal basis. -/
theorem projectionForm_eq_of_span_eq {x y u v : Total} (hx : round x x = 1)
    (hy : round y y = 1) (hxy : round x y = 0) (hu : round u u = 1)
    (hv : round v v = 1) (huv : round u v = 0)
    (hplane : Submodule.span ℝ {x,y} = Submodule.span ℝ {u,v}) (z : Total) :
    projectionForm x y z = projectionForm u v z := by
  have he (a b : Total) : round (frameProjection a b z) z = projectionForm a b z := by
    rw [frameProjection,round_add,round_smul,round_smul]; unfold projectionForm; ring
  rw [← he,← he,frameProjection_eq hx hy hxy hu hv huv hplane]

/-- For every probe simultaneously the projector of a low-energy plane is
close to the projector of one fixed zero plane. No adapted basis occurs in
the conclusion. -/
theorem close_zero_projection {p x y : Total} (hp₁ : lengthSq p.1 = 1)
    (hp₂ : lengthSq p.2 = 1) (hx : round x x = 1) (hy : round y y = 1)
    (hxy : round x y = 0) (htx : tangent p x) (hty : tangent p y)
    {r : ℝ} (hr : 0 < r) (he : bracketEnergy p x y r < 1/4) :
    ∃ q u w : Vec, lengthSq q = 1 ∧ lengthSq u = 1 ∧ lengthSq w = 1 ∧
      p.1 ⬝ᵥ u = 0 ∧ q ⬝ᵥ w = 0 ∧ bracketEnergy (p.1,q) (u,0) (0,w) r = 0 ∧
      ∀ z, round z z = 1 →
        lengthSq (p.2-q) + (projectionForm x y z-projectionForm (u,0) (0,w) z)^2 ≤
          64*max 33 (16/r)*bracketEnergy p x y r := by
  obtain ⟨a,b,q,u,w,hab,hq,hu,hw,hpu,hqw,hz,hd⟩ :=
    round_frame_close_to_zero hp₁ hp₂ hx hy hxy htx hty hr he
  refine ⟨q,u,w,hq,hu,hw,hpu,hqw,hz,?_⟩
  intro z hprobe
  let X := frameCombination a b x y
  let Y := frameCombination (-b) a x y
  have hunit (m n : ℝ) (hmn : m^2+n^2=1) :
      round (frameCombination m n x y) (frameCombination m n x y) = 1 := by
    simp only [frameCombination,round_add,round_smul]
    rw [round_comm x,round_add,round_smul,round_smul,round_comm y (m • x+n • y),round_add,
      round_smul,round_smul,hx,hy,hxy,round_comm y x,hxy]
    linarith only [hmn]
  have hdist := projectionForm_displacement X Y (u,0) (0,w) z (hunit _ _ hab)
    (hunit _ _ (by linarith only [hab])) (by simpa [round,lengthSq] using hu)
    (by simpa [round,lengthSq] using hw) hprobe
  rw [show projectionForm X Y z = projectionForm x y z from rotated_projectionForm a b hab x y z] at hdist
  change lengthSq (p.2-q)+round (X-(u,0)) (X-(u,0))+round (Y-(0,w)) (Y-(0,w)) ≤ _ at hd
  linarith only [hd,hdist,lengthSq_nonneg (p.2-q)]

end Petersen.Background
