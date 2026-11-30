import Petersen.DiagonalAxisRegularity

/-! # The complete Schur correction of an even diagonal-channel test on a flat torus -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation Matrix MetricFamily Schur Antipodal Reflection
open scoped Matrix
local notation "T" => Background.Total

def evenAxes (b : Vec) (W : Axes) : Axes :=
  (W.1-(b ⬝ᵥ W.1) • b,W.2-(b ⬝ᵥ W.2) • b)

def oddAxes (b : Vec) (W : Axes) : Axes := ((b ⬝ᵥ W.1) • b,(b ⬝ᵥ W.2) • b)

theorem prescribed_even_angular {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t)
    (W : Axes) (q a c : ℝ) (Y : T) : prescribed p ht (evenAxes b W) q (angular p b a c) Y=
      metric p ht (angular p b a c) Y := by
  simp only [prescribed_apply,evenAxes,(evenTensors_angular hp ht W.1 a c Y).1,(evenTensors_angular hp ht W.2 a c Y).2,
    add_zero,mul_zero]

private theorem angular_project (p : T) (b : Vec) (a : ℝ) :
    tangentProjection p.2 (a • (b ⨯₃ p.2))=a • (b ⨯₃ p.2) := by
  simp [tangentProjection_apply]

private theorem angular_correction {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) (F : Tensor)
    (hF : ∀ a c Y,F (angular p b a c) Y=metric p ht (angular p b a c) Y)
    (hS : ∀ X Y,F X Y=F Y X) (hC : StrictlyPositive (vertical p.2 F)) (a : ℝ) :
    correction (mixed p.2 F) (vertical p.2 F) (a • (b ⨯₃ p.1))= -(t/(1+t)*a) • (b ⨯₃ p.2) := by
  let r := t/(1+t)*a
  let H := angular p b a r
  have hH (v : Vec) : blockForm (upperBlock (abBase t) (mixed p.2 F) (vertical p.2 F)) (mixed p.2 F) (vertical p.2 F) H (0,v)=0 := by
    simp only [blockForm,mixed_pair,vertical_pair]
    change pair _ H.1 0+F (H.1,0) (0,tangentProjection p.2 v)+F (0,0) (0,tangentProjection p.2 H.2)+
      (F (0,tangentProjection p.2 H.2) (0,tangentProjection p.2 v)+(p.2 ⬝ᵥ H.2)*(p.2 ⬝ᵥ v))=0
    have h0 : F (0,0)=0 := F.map_zero
    have htang : p.2 ⬝ᵥ H.2=0 := (angular_tangent p b a r).2
    have hproj : tangentProjection p.2 H.2=H.2 := angular_project p b r
    simp only [pair,mulVec_zero,dotProduct_zero,zero_add,h0,LinearMap.zero_apply,add_zero,htang,zero_mul,hproj]
    rw [←LinearMap.add_apply,←map_add,show ((H.1,0)+(0,H.2) : T)=H by simp]
    have hv : p.2 ⬝ᵥ tangentProjection p.2 v=0 := by simp [tangentProjection_apply,dotProduct_sub,dotProduct_smul,hp.second_unit]
    exact (hF a r _).trans ((angular_horizontal hp ht a r).mpr rfl _ hv)
  have he := (horizontal_iff (abBase t) (mixed p.2 F) (vertical p.2 F) (vertical_symm p.2 hS) hC H).mp hH
  have hv := congrArg Prod.snd he
  change r • (b ⨯₃ p.2)= -correction (mixed p.2 F) (vertical p.2 F) (a • (b ⨯₃ p.1)) at hv
  simpa only [neg_smul,neg_neg] using (congrArg Neg.neg hv).symm

/-- If the prescribed tensor agrees with the background whenever one argument
is angular, the assembled Schur metric has exactly the background angular
Gram matrix. In particular the extra horizontal coefficient and every
one of its higher derivatives vanish on this torus. -/
theorem assemble_angular {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) (F : Tensor)
    (hF : ∀ a c Y,F (angular p b a c) Y=metric p ht (angular p b a c) Y)
    (hS : ∀ X Y,F X Y=F Y X) (hC : StrictlyPositive (vertical p.2 F)) (a c u v : ℝ) :
    assemble p.2 t F (angular p b a c) (angular p b u v)=metric p ht (angular p b a c) (angular p b u v) := by
  let β := b ⨯₃ p.1
  let γ := b ⨯₃ p.2
  let r := t/(1+t)
  have hp₁ : β ⬝ᵥ β=1 := by
    simp [β,cross_dot_cross,hp.axis_unit,hp.first_unit,hp.first_perp]
  have hv (a c : ℝ) : c • γ+correction (mixed p.2 F) (vertical p.2 F) (a • β)=(c-r*a) • γ := by
    rw [angular_correction hp ht F hF hS hC,←add_smul]; rfl
  have vp (s w : ℝ) : pair (vertical p.2 F) (s • γ) (w • γ)=
      metric p ht (angular p b 0 s) (angular p b 0 w) := by
    simp only [vertical_pair,γ,angular_project,dotProduct_smul,dot_cross_self,smul_zero,zero_mul,add_zero]
    simpa only [angular,zero_smul] using hF 0 s (angular p b 0 w)
  rw [assemble,blockCLM_apply,complete_square _ _ _ (vertical_symm p.2 hS) hC.isUnit_det]
  change pair (abBase t) (a • β) (u • β)+pair (vertical p.2 F)
    (c • γ+correction _ _ (a • β)) (v • γ+correction _ _ (u • β))=_
  rw [hv,hv,vp,base_pair,smul_dotProduct,dotProduct_smul,hp₁,angular_metric hp ht,angular_metric hp ht]
  dsimp only [r]
  simp only [smul_eq_mul]
  field_simp [show 1+t≠0 by linarith,show 1+2*t≠0 by linarith]; ring

theorem even_form_angular {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ)
    (hC : StrictlyPositive (vertical p.2 (prescribed p ht (evenAxes b W) q))) (a c u v : ℝ) :
    form p ht (evenAxes b W) q (angular p b a c) (angular p b u v)=metric p ht (angular p b a c) (angular p b u v) :=
  assemble_angular hp ht _ (prescribed_even_angular hp ht W q) (fun X Y=>prescribed_symmetric p X Y ht _ q) hC a c u v

theorem flip_evenAxes {b : Vec} (hb : b ⬝ᵥ b=1) (W : Axes) : flipAxes b (evenAxes b W)=evenAxes b W := by
  apply Prod.ext <;> simp [flipAxes,evenAxes,reflect_apply,dotProduct_sub,dotProduct_smul,hb]

end Petersen.DiagonalAxes
