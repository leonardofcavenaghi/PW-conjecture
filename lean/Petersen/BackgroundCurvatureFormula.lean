import Petersen.BackgroundCurvatureBound
import Mathlib.LinearAlgebra.Determinant

/-! # The background Riemann numerator as a rational ambient formula -/

noncomputable section
namespace Petersen.BackgroundCurvature
open Manifold Matrix
open scoped Matrix EuclideanSpace ContDiff

local notation "V" => Background.Vec
local notation "T" => Background.Total

theorem oriented_cross (R : Orthogonal) :
    ∃ d : ℝ, d*d=1 ∧ ∀ x y : V, ambientMap R x ⨯₃ ambientMap R y = d • ambientMap R (x ⨯₃ y) := by
  let A := ambientMap R
  let d := LinearMap.det A.toLinearMap
  have ht (u v w : V) : A u ⬝ᵥ (A v ⨯₃ A w) = d * (u ⬝ᵥ (v ⨯₃ w)) := by
    have h := (Pi.basisFun ℝ (Fin 3)).det_comp A.toLinearMap ![u,v,w]
    have he : A.toLinearMap ∘ ![u,v,w] = ![A u,A v,A w] := by funext i; fin_cases i <;> rfl
    rw [he,Pi.basisFun_det_apply,Pi.basisFun_det_apply] at h
    simpa only [triple_product_eq_det] using h
  have HC (x y : V) : A x ⨯₃ A y = d • A (x ⨯₃ y) := by
    let z := A x ⨯₃ A y - d • A (x ⨯₃ y)
    have h (u : V) : u ⬝ᵥ z = 0 := by
      obtain ⟨u,rfl⟩ := A.surjective u
      simp only [z,dotProduct_sub,dotProduct_smul,smul_eq_mul,ht,
        show ∀ x y, A x ⬝ᵥ A y = x ⬝ᵥ y from ambientMap_dot R,sub_self]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (h z))
  refine ⟨d,?_,HC⟩
  let x : V := ![1,0,0]
  let y : V := ![0,1,0]
  have h : (A x ⨯₃ A y) ⬝ᵥ (A x ⨯₃ A y) = 1 := by
    simp [cross_dot_cross,A,ambientMap_dot,x,y]
  rw [HC,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    show ∀ a b, A a ⬝ᵥ A b = a ⬝ᵥ b from ambientMap_dot R] at h
  simpa [cross_dot_cross,x,y] using h

/-- The vertical curvature contribution in Cartesian coordinates. -/
def verticalTerm (p x y : T) : V :=
  (2:ℝ) • (x.1 ⨯₃ y.1 + x.2 ⨯₃ y.2) + (Background.momentum p x ⨯₃ Background.momentum p y)

/-- The Cheeger numerator in ambient round covectors. The denominator is at
least three at every pair of unit sphere points. -/
def ambientNumerator (p x y : T) : ℝ :=
  let c := p.1 ⬝ᵥ p.2
  let v := verticalTerm p x y
  let a := p.1 ⬝ᵥ v
  let b := p.2 ⬝ᵥ v
  (Background.bracketEnergy p x y (1/4) +
    (v ⬝ᵥ v + (2*(a*a+b*b)+c*(a*b+b*a))/(4-c*c))/4)/2

theorem ambientNumerator_orthogonal (R : Orthogonal) (p x y : T) :
    ambientNumerator (ambientTotal R p) (ambientTotal R x) (ambientTotal R y) =
      ambientNumerator p x y := by
  obtain ⟨d,hd,HC⟩ := oriented_cross R
  let A := ambientMap R
  have hm (v : T) : Background.momentum (ambientTotal R p) (ambientTotal R v) = d • A (Background.momentum p v) := by
    change A p.1 ⨯₃ A v.1 + A p.2 ⨯₃ A v.2 = d • A (p.1 ⨯₃ v.1+p.2 ⨯₃ v.2)
    rw [A.map_add,smul_add,HC,HC]
  have hs (v w : V) : (d • v) ⨯₃ (d • w) = v ⨯₃ w := by
    simp only [map_smul,LinearMap.smul_apply,smul_smul,hd,one_smul]
  have hv : verticalTerm (ambientTotal R p) (ambientTotal R x) (ambientTotal R y) = d • A (verticalTerm p x y) := by
    simp only [verticalTerm,hm]
    change (2:ℝ) • (A x.1 ⨯₃ A y.1 + A x.2 ⨯₃ A y.2) + ((d • A _) ⨯₃ (d • A _)) = _
    rw [hs,HC,HC,HC,
      ← smul_add,smul_comm (2:ℝ) d,A.map_add,A.map_smul,A.map_add,smul_add]
    exact (smul_add d _ _).symm
  have hd' (u v : V) : A u ⬝ᵥ A v = u ⬝ᵥ v := ambientMap_dot R u v
  have hf (w : T) : (ambientTotal R w).1 = A w.1 := rfl
  have hg (w : T) : (ambientTotal R w).2 = A w.2 := rfl
  simp only [ambientNumerator,hv,hf,hg,bracketEnergy_orthogonal,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hd',← mul_assoc,one_mul,mul_mul_mul_comm d _ d _,hd]

open Certificate Certificate.BackgroundJets Certificate.CheegerCurvature

private theorem vertical_center {c s : ℝ} (h : c^2+s^2=1) (x y : Coords) :
    verticalTerm (CheegerCurvature.center c s) (embed c s x) (embed c s y) = (frameForms c s x y).vertical := by
  rw [verticalTerm,embed_momentum h,embed_momentum h]
  ext k; fin_cases k <;> simp [embed,frameForms,cross3,cross_apply,area] <;> ring

private theorem ambient_center {c s : ℝ} (h : c^2+s^2=1) (x y : Coords) :
    ambientNumerator (CheegerCurvature.center c s) (embed c s x) (embed c s y) =
      pairing c s (frameForms c s x y) (frameForms c s x y) := by
  rw [ambientNumerator,vertical_center h,bracketEnergy_embed h]
  let f := frameForms c s x y
  have hd (a b : V) : a ⬝ᵥ b = dot3 a b := by simp [dot3,Matrix.vec3_dotProduct]
  change (f.first^2+f.second^2+(1/4)*dot3 f.lie f.lie + _) / 2 = pairing c s f f
  simp [CheegerCurvature.center,pairing,verticalPair,axisCorrection,hd,dot3]
  ring

/-- A globally valid rational formula for the intrinsic curvature of the
actual background, using only ambient dot products and cross products. -/
theorem intrinsic_eq_ambient (p : Petersen.Total) (X Y : E₄) :
    curvatureNumerator (Cheeger.totalMetric (t:=1) (by norm_num)) p X Y =
      ambientNumerator (Cheeger.ambientPoint p) (flatVector p X) (flatVector p Y) := by
  obtain ⟨c,s,h,R,rfl⟩ := standard_center_orbit p
  obtain ⟨X₀,rfl⟩ := (tangentChange R (center h)).surjective X
  obtain ⟨Y₀,rfl⟩ := (tangentChange R (center h)).surjective Y
  obtain ⟨v,rfl⟩ := (chartChange h).surjective X₀
  obtain ⟨w,rfl⟩ := (chartChange h).surjective Y₀
  obtain ⟨x,rfl⟩ := vector_surjective v
  obtain ⟨y,rfl⟩ := vector_surjective w
  rw [ambient_totalMap,flatVector_orthogonal,flatVector_orthogonal,ambientNumerator_orthogonal,
    intrinsic_orthogonal,intrinsic_eq_chartNumerator h,flatVector_center,flatVector_center,chartNumerator_eq h]
  exact (ambient_center h _ _).symm

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {z : F}

theorem smoothDot {f g : F → V}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun r => f r ⬝ᵥ g r) z :=
  (Cheeger.dotB.contDiff.contDiffAt.comp z hf).clm_apply hg

theorem smoothCross {f g : F → V}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun r => f r ⨯₃ g r) z :=
  (RotationExpansion.hat.contDiff.contDiffAt.comp z hf).clm_apply hg

theorem smoothMomentum {p x : F → T}
    (hp : ContDiffAt ℝ ∞ p z) (hx : ContDiffAt ℝ ∞ x z) :
    ContDiffAt ℝ ∞ (fun r => Background.momentum (p r) (x r)) z :=
  (Cheeger.momentumL.contDiff.contDiffAt.comp z hp).clm_apply hx

attribute [local fun_prop] smoothDot smoothCross smoothMomentum

private theorem verticalTerm_smooth {p x y : F → T}
    (hp : ContDiffAt ℝ ∞ p z) (hx : ContDiffAt ℝ ∞ x z) (hy : ContDiffAt ℝ ∞ y z) :
    ContDiffAt ℝ ∞ (fun r => verticalTerm (p r) (x r) (y r)) z := by
  unfold verticalTerm
  fun_prop

private theorem energy_smooth {p x y : F → T}
    (hp : ContDiffAt ℝ ∞ p z) (hx : ContDiffAt ℝ ∞ x z) (hy : ContDiffAt ℝ ∞ y z) :
    ContDiffAt ℝ ∞ (fun r => Background.bracketEnergy (p r) (x r) (y r) (1/4)) z := by
  unfold Background.bracketEnergy
  fun_prop

attribute [local fun_prop] verticalTerm_smooth energy_smooth

/-- Smoothness under simultaneous variation of the base and both input vectors.
The unit hypotheses are needed at the center of differentiation alone. -/
theorem ambientNumerator_smooth {p x y : F → T}
    (hp : ContDiffAt ℝ ∞ p z) (hx : ContDiffAt ℝ ∞ x z) (hy : ContDiffAt ℝ ∞ y z)
    (h₁ : (p z).1 ⬝ᵥ (p z).1 = 1) (h₂ : (p z).2 ⬝ᵥ (p z).2 = 1) :
    ContDiffAt ℝ ∞ (fun r => ambientNumerator (p r) (x r) (y r)) z := by
  have hd : 4 - ((p z).1 ⬝ᵥ (p z).2)*((p z).1 ⬝ᵥ (p z).2) ≠ 0 := by
    have h := Background.lengthSq_nonneg ((p z).1 ⨯₃ (p z).2)
    rw [Background.lengthSq,cross_dot_cross,h₁,h₂,dotProduct_comm (p z).2 (p z).1] at h
    linarith
  unfold ambientNumerator
  fun_prop (disch := assumption)

/-- Inversion of the ambient half-cometric preserves smooth dependence on
the point and the ambient vector. -/
theorem flat_smooth {p x : F → T} (hp : ContDiffAt ℝ ∞ p z) (hx : ContDiffAt ℝ ∞ x z) :
    ContDiffAt ℝ ∞ (fun r => (Background.cometricEquiv (p r) (t:=1) (by norm_num)).symm (x r)) z := by
  let G (q : T) := (Background.cometricEquiv q (t:=1) (by norm_num)).toContinuousLinearEquiv
  have he : (fun r => (G (p r)).toContinuousLinearMap) =
      fun r => ContinuousLinearMap.id ℝ T + (Cheeger.rotationL (p r)).comp (Cheeger.momentumL (p r)) := by
    funext r
    ext v i <;> simp [G,Background.cometricHalf,Cheeger.rotationL,Cheeger.momentumL,
      Background.cometricEquiv]
  have hs : ContDiffAt ℝ ∞ (fun r => (G (p r)).toContinuousLinearMap) z := by
    rw [he]
    exact contDiffAt_const.add ((Cheeger.rotationL.contDiff.contDiffAt.comp z hp).clm_comp
      (Cheeger.momentumL.contDiff.contDiffAt.comp z hp))
  have hi := (contDiffAt_map_inverse (n:=∞) (G (p z))).comp z hs
  have h := hi.clm_apply hx
  simpa only [Function.comp_apply,ContinuousLinearMap.inverse_equiv] using h

open Bundle in
/-- Intrinsic smoothness on every moving pair of tangent vectors. The input
maps to the tangent bundle are smooth in its manifold structure. -/
theorem intrinsic_smooth {p : F → Petersen.Total} {X Y : F → E₄}
    (hX : ContMDiffAt 𝓘(ℝ,F) totalModel.tangent ∞
      (fun r => TotalSpace.mk' E₄ (E := TangentSpace totalModel) (p r) (X r)) z)
    (hY : ContMDiffAt 𝓘(ℝ,F) totalModel.tangent ∞
      (fun r => TotalSpace.mk' E₄ (E := TangentSpace totalModel) (p r) (Y r)) z) :
    ContDiffAt ℝ ∞ (fun r => curvatureNumerator (Cheeger.totalMetric (t:=1) (by norm_num)) (p r) (X r) (Y r)) z := by
  have hp : ContDiffAt ℝ ∞ (fun r => Cheeger.ambientPoint (p r)) z :=
    contMDiffAt_iff_contDiffAt.mp (Cheeger.ambientPoint_smooth.contMDiffAt.comp z (contMDiffAt_totalSpace.mp hX).1)
  have hD (U : F → E₄) (hU : ContMDiffAt 𝓘(ℝ,F) totalModel.tangent ∞
      (fun r => TotalSpace.mk' E₄ (E := TangentSpace totalModel) (p r) (U r)) z) :
      ContDiffAt ℝ ∞ (fun r => (Cheeger.ambientD (p r)) (U r)) z := by
    have h := (Cheeger.ambientPoint_smooth.contMDiff_tangentMap (m:=∞) (by simp)).contMDiffAt.comp z hU
    have h₂ := (contMDiffAt_totalSpace.mp h).2
    simp only [trivializationAt_model_space_apply,Function.comp_apply,tangentMap,Cheeger.ambientD_eq] at h₂
    exact contMDiffAt_iff_contDiffAt.mp h₂
  simp_rw [intrinsic_eq_ambient]
  exact ambientNumerator_smooth hp (flat_smooth hp (hD X hX)) (flat_smooth hp (hD Y hY))
    (Cheeger.point_unit (p z).1) (Cheeger.point_unit (p z).2)

end Smooth

end Petersen.BackgroundCurvature
