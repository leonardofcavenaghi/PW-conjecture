import Petersen.CompactPlanes
import Petersen.SectionalPlane

/-! # Transfer between compact normalized frames and every true tangent two-plane -/

noncomputable section
namespace Petersen.CompactPlanes
open Background Matrix Submodule
open scoped Matrix

private theorem round_pos' {u : Background.Total} (hu : u≠0) : 0<Background.round u u := by
  have ha := lengthSq_nonneg u.1
  have hb := lengthSq_nonneg u.2
  change 0<lengthSq u.1+lengthSq u.2
  by_contra! h
  exact hu (Prod.ext (dotProduct_self_eq_zero.mp (by change lengthSq u.1=0;linarith))
    (dotProduct_self_eq_zero.mp (by change lengthSq u.2=0;linarith)))

private def unit (u : Background.Total) := (√(Background.round u u))⁻¹ • u

private theorem unit_len {u : Background.Total} (hu : u≠0) : Background.round (unit u) (unit u)=1 := by
  have h := round_pos' hu
  have h₁ := Real.sq_sqrt h.le
  have h₂ := (Real.sqrt_pos.mpr h).ne'
  let B := Cheeger.roundB
  change B ((√(Background.round u u))⁻¹ • u) ((√(Background.round u u))⁻¹ • u)=1
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change _ * (_ * Background.round u u)=1
  field_simp
  nlinarith only [h₁]

private theorem tangent_smul {p x : Background.Total} (hx : tangent p x) (r : ℝ) : tangent p (r • x) := by
  simp [tangent,dotProduct_smul,hx.1,hx.2]

private theorem frame_independent (f : Frame) : LinearIndependent ℝ ![f.1.2.1,f.1.2.2] := by
  let x := f.1.2.1
  let y := f.1.2.2
  have hxx : Cheeger.roundB x x=1 := f.2.2.2.2.2.1
  have hyy : Cheeger.roundB y y=1 := f.2.2.2.2.2.2.1
  have hxy : Cheeger.roundB x y=0 := f.2.2.2.2.2.2.2
  refine linearIndependent_fin2.mpr ⟨?_,?_⟩
  · change y≠0; intro he; rw [he,map_zero] at hyy; simp at hyy
  · intro a he
    change a • y=x at he
    have H := congrArg (Cheeger.roundB x) he
    rw [map_smul,hxy,hxx,smul_zero] at H
    exact zero_ne_one H

theorem plane_independent {t : ℝ} (ht : 0<t) (f : Frame) : LinearIndependent ℝ ![first ht f,second ht f] := by
  let D : E₄ →ₗ[ℝ] Background.Total := (cometricEquiv (Cheeger.ambientPoint (base f)) ht).symm.toLinearMap.comp
    (Cheeger.ambientD (base f)).toLinearMap
  have h : D ∘ ![first ht f,second ht f] = ![f.1.2.1,f.1.2.2] := by
    funext i; fin_cases i
    · exact first_flat ht f
    · exact second_flat ht f
  exact LinearIndependent.of_comp D (h ▸ frame_independent f)

def plane {t : ℝ} (ht : 0<t) (f : Frame) : PlaneFrame :=
  ⟨base f,first ht f,second ht f,plane_independent ht f⟩

/-- Round Gram-Schmidt in inverse half-cometric coordinates produces a compact
frame over exactly the same point and tangent two-plane. -/
theorem represents {t : ℝ} (ht : 0<t) (v : PlaneFrame) :
    ∃ f : Frame, base f=v.p ∧ span ℝ {first ht f,second ht f}=span ℝ {v.X,v.Y} := by
  let P := Cheeger.ambientPoint v.p
  let D : E₄ →ₗ[ℝ] Background.Total := (cometricEquiv P ht).symm.toLinearMap.comp (Cheeger.ambientD v.p).toLinearMap
  have hD : Function.Injective D := (cometricEquiv P ht).symm.injective.comp (Cheeger.ambientD_injective _)
  let A := D v.X
  let B := D v.Y
  have hm : D ∘ ![v.X,v.Y] = ![A,B] := by funext i; fin_cases i <;> rfl
  have hI : LinearIndependent ℝ ![A,B] := hm ▸ v.independent.map' D (LinearMap.ker_eq_bot.mpr hD)
  obtain ⟨hB,hn⟩ := linearIndependent_fin2.mp hI
  change B≠0 at hB
  change ∀ r : ℝ, r • B ≠ A at hn
  let y := unit B
  let a := Cheeger.roundB y A
  let r := A-a • y
  have hr : r≠0 := by
    intro he
    have he' := sub_eq_zero.mp he
    exact hn (a*(√(Background.round B B))⁻¹) ((smul_smul a _ B).symm.trans he'.symm)
  let x := unit r
  have hyy : Cheeger.roundB y y=1 := unit_len hB
  have hor : Cheeger.roundB y r=0 := by
    change Cheeger.roundB y (A-a • y)=0
    rw [map_sub,map_smul,smul_eq_mul,hyy,mul_one,sub_self]
  have hxy : Background.round x y=0 := by
    rw [Background.round_comm]
    change Cheeger.roundB y ((√(Background.round r r))⁻¹ • r)=0
    rw [map_smul,hor,smul_zero]
  have hyt : tangent P y := tangent_smul (BackgroundTime.flatVector_tangent ht v.p v.Y) _
  have hxt : tangent P x := by
    apply tangent_smul (x:=r)
    have ha : tangent P A := BackgroundTime.flatVector_tangent ht v.p v.X
    change P.1 ⬝ᵥ (A.1-a • y.1)=0 ∧ P.2 ⬝ᵥ (A.2-a • y.2)=0
    simp only [dotProduct_sub,dotProduct_smul,ha.1,ha.2,hyt.1,hyt.2,smul_zero,sub_self,and_self]
  let f : Frame := ⟨(P,x,y),Cheeger.point_unit _,Cheeger.point_unit _,hxt,hyt,unit_len hr,hyy,hxy⟩
  have hp : base f=v.p := by
    apply Prod.ext <;> apply Subtype.ext
    · exact Cheeger.coords.symm_apply_apply _
    · exact Cheeger.coords.symm_apply_apply _
  refine ⟨f,hp,?_⟩
  have he (u : E₄) : D u=BackgroundTime.flatVector ht (base f) u :=
    (congrArg (fun p => BackgroundTime.flatVector ht p u) hp).symm
  have hxf : D (first ht f)=x := (he _).trans (first_flat ht f)
  have hyf : D (second ht f)=y := (he _).trans (second_flat ht f)
  apply Submodule.map_injective_of_injective hD
  simp only [Submodule.map_span,Set.image_pair,hxf,hyf]
  change span ℝ {x,y}=span ℝ {A,B}
  let M := span ℝ {A,B}
  let N := span ℝ {x,y}
  have hA : A∈M := subset_span (by simp)
  have hBm : B∈M := subset_span (by simp)
  have hx : x∈N := subset_span (by simp)
  have hy : y∈N := subset_span (by simp)
  have hyM : y∈M := M.smul_mem _ hBm
  have hxM : x∈M := M.smul_mem _ (M.sub_mem hA (M.smul_mem a hyM))
  have hu (w : Background.Total) (hw : w≠0) : (√(Background.round w w)) • unit w = w := by
    simp [unit,smul_smul,(Real.sqrt_pos.mpr (round_pos' hw)).ne']
  have hBN : B∈N := hu B hB ▸ N.smul_mem _ hy
  have hrN : r∈N := hu r hr ▸ N.smul_mem _ hx
  have hAN : A∈N := (sub_add_cancel A (a • y)) ▸ N.add_mem hrN (N.smul_mem a hy)
  exact le_antisymm (span_le.mpr (Set.insert_subset hxM (Set.singleton_subset_iff.mpr hyM)))
    (span_le.mpr (Set.insert_subset hAN (Set.singleton_subset_iff.mpr hBN)))

/-- The compact collection of frames detects positivity for *any* smooth
metric, even though its normalization uses a fixed background time. -/
theorem positive_iff {t : ℝ} (ht : 0<t) (g : TotalMetric) :
    PositiveSectionalCurvature g ↔ ∀ f : Frame, 0<numerator ht g f := by
  constructor
  · intro h f; exact h _ _ _ (plane_independent ht f)
  · intro h
    apply (sectional_positive_iff g).mpr
    intro v
    obtain ⟨f,hp,hs⟩ := represents ht v
    rw [← sectional_eq_of_span g (plane ht f) v hp hs]
    exact div_pos (h f) (areaSq_pos g _)

end Petersen.CompactPlanes
