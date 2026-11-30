import Petersen.Background
import Petersen.CertificateBackground

/-! # The closed axis inverse in the background metric jet computation -/
open Matrix
open scoped Matrix
namespace Petersen.Certificate
open Petersen.Background

theorem axisOperator_one (p : Background.Total) (hp : p.1 ⬝ᵥ p.1 = 1)
    (hq : p.2 ⬝ᵥ p.2 = 1) (w : Background.Vec) :
    axisOperator p 1 w = (3:ℝ) • w - (w ⬝ᵥ p.1) • p.1 - (w ⬝ᵥ p.2) • p.2 := by
  change (1:ℝ)⁻¹ • w + (p.1 ⨯₃ (w ⨯₃ p.1) + p.2 ⨯₃ (w ⨯₃ p.2)) = _
  rw [cross_cross_eq_smul_sub_smul', cross_cross_eq_smul_sub_smul', hp, hq]
  ext i
  simp
  ring

theorem axisInverse_pair (p : Background.Total) (hp : p.1 ⬝ᵥ p.1 = 1)
    (hq : p.2 ⬝ᵥ p.2 = 1) (v w : Background.Vec) :
    w ⬝ᵥ (axisEquiv p (t:=1) (by norm_num)).symm v =
      (w ⬝ᵥ v + (2*((p.1 ⬝ᵥ w)*(p.1 ⬝ᵥ v) + (p.2 ⬝ᵥ w)*(p.2 ⬝ᵥ v)) +
        (p.1 ⬝ᵥ p.2)*((p.1 ⬝ᵥ w)*(p.2 ⬝ᵥ v) + (p.2 ⬝ᵥ w)*(p.1 ⬝ᵥ v)))/
        (4-(p.1 ⬝ᵥ p.2)^2))/3 := by
  let k := p.1 ⬝ᵥ p.2
  have hk : 4-k^2 ≠ 0 := by
    have h : 0 ≤ (p.1 ⨯₃ p.2) ⬝ᵥ (p.1 ⨯₃ p.2) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [cross_dot_cross, hp, hq, dotProduct_comm p.2 p.1] at h
    dsimp [k]; nlinarith
  obtain ⟨x,rfl⟩ := (axisEquiv p (t:=1) (by norm_num)).surjective v
  rw [LinearEquiv.symm_apply_apply]
  change _ = (_ + (_ + _)/_)/_
  have hx : axisEquiv p (t:=1) (by norm_num) x = _ := axisOperator_one p hp hq x
  rw [hx]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hp, hq, mul_one]
  rw [dotProduct_comm p.2 p.1, dotProduct_comm w p.1, dotProduct_comm w p.2,
    dotProduct_comm x p.1, dotProduct_comm x p.2]
  change _ = (_ + (_ + _)/(4-k^2))/_
  field_simp [hk]
  dsimp [k]
  ring

theorem metric_axis_contraction (p : Background.Total) (hp : p.1 ⬝ᵥ p.1 = 1)
    (hq : p.2 ⬝ᵥ p.2 = 1) (x y : Background.Total) :
    Background.metric p (t:=1) (by norm_num) x y =
      (Background.round x y - (Background.momentum p y ⬝ᵥ Background.momentum p x +
        BackgroundJets.axisCorrection 2 (p.1 ⬝ᵥ p.2) p.1 p.2
          (Background.momentum p y) (Background.momentum p x)/(4-(p.1 ⬝ᵥ p.2)^2))/3)/2 := by
  rw [Background.metric_woodbury, axisInverse_pair _ hp hq]
  simp only [BackgroundJets.axisCorrection, BackgroundJets.dot3, Matrix.vec3_dotProduct]

/-- Dual of the Killing field in the compressed axis-space coordinates. -/
theorem metric_rotation (p : Background.Total) (x : Background.Total) (w : Background.Vec) :
    Background.metric p (t:=1) (by norm_num) x (Background.rotation p w) =
      w ⬝ᵥ (Background.axisEquiv p (t:=1) (by norm_num)).symm (Background.momentum p x) / 2 := by
  let U := (Background.axisEquiv p (t:=1) (by norm_num)).symm (Background.momentum p x)
  have hu : U + Background.momentum p (Background.rotation p U) = Background.momentum p x := by
    have H := (Background.axisEquiv p (t:=1) (by norm_num)).apply_symm_apply (Background.momentum p x)
    change (1:ℝ)⁻¹ • U + Background.momentum p (Background.rotation p U) = _ at H
    simpa using H
  have hpair : Background.momentum p (Background.rotation p w) ⬝ᵥ U =
      Background.momentum p (Background.rotation p U) ⬝ᵥ w := by
    rw [← Background.adjoint, ← Background.adjoint, Background.round_comm]
  rw [Background.metric_woodbury, Background.adjoint]
  change (_ - _ ⬝ᵥ U)/2 = (w ⬝ᵥ U)/2
  rw [hpair, ← hu, add_dotProduct, dotProduct_comm w U]
  ring

/-- Dual of the vertical rotation field, retaining its second-factor round term. -/
theorem metric_vertical (p : Background.Total) (hq : p.2 ⬝ᵥ p.2 = 1)
    (x : Background.Total) (w : Background.Vec) :
    Background.metric p (t:=1) (by norm_num) x (0, w ⨯₃ p.2) =
      ((p.2 ⨯₃ x.2) ⬝ᵥ w - (w-(w ⬝ᵥ p.2) • p.2) ⬝ᵥ
        (Background.axisEquiv p (t:=1) (by norm_num)).symm (Background.momentum p x))/2 := by
  have hm : Background.momentum p (0, w ⨯₃ p.2) = w - (w ⬝ᵥ p.2) • p.2 := by
    change p.1 ⨯₃ 0 + p.2 ⨯₃ (w ⨯₃ p.2) = _
    simp [cross_cross_eq_smul_sub_smul', hq]
  rw [Background.metric_woodbury, hm]
  congr 2
  simp [Background.round, triple_product_permutation x.2 w p.2,
    dotProduct_comm (p.2 ⨯₃ x.2) w]

end Petersen.Certificate
