import Petersen.Perturbation

/-! # First-factor antipodal symmetry in Lemma 5.2 -/

noncomputable section
namespace Petersen.Antipodal

open Background Perturbation Matrix
open scoped Matrix

def flipFirst : Background.Total →ₗ[ℝ] Background.Total :=
  (-LinearMap.id : Vec →ₗ[ℝ] Vec).prodMap LinearMap.id

@[simp] theorem fst_flip (p : Background.Total) : (flipFirst p).1 = -p.1 := rfl
@[simp] theorem snd_flip (p : Background.Total) : (flipFirst p).2 = p.2 := rfl

theorem momentum_flip (p v : Background.Total) : momentum (flipFirst p) (flipFirst v) = momentum p v := by
  change (-p.1) ⨯₃ (-v.1) + p.2 ⨯₃ v.2 = _
  simp [momentum]

theorem rotation_flip (p : Background.Total) (w : Vec) : rotation (flipFirst p) w = flipFirst (rotation p w) := by
  apply Prod.ext <;> simp [rotation]

theorem cometric_flip (p v : Background.Total) (t : ℝ) :
    cometricHalf (flipFirst p) t (flipFirst v) = flipFirst (cometricHalf p t v) := by
  change flipFirst v + t • rotation (flipFirst p) (momentum (flipFirst p) (flipFirst v)) =
    flipFirst (v + t • rotation p (momentum p v))
  rw [momentum_flip, rotation_flip, map_add, map_smul]

theorem metric_flip (p v w : Background.Total) {t : ℝ} (ht : 0 < t) :
    metric (flipFirst p) ht (flipFirst v) (flipFirst w) = metric p ht v w := by
  obtain ⟨u, rfl⟩ := (cometricEquiv p ht).surjective v
  rw [cometricEquiv_apply, ← cometric_flip, ← cometricEquiv_apply _ ht, ← cometricEquiv_apply _ ht]
  simp [metric, round]

private theorem flat_neg (p v w : Background.Total) {t : ℝ} (ht : 0 < t) :
    flat p ht (-v) w = -flat p ht v w := by
  simp [flat, metric, round]
  ring

theorem K_flat (p x : Background.Total) {t : ℝ} (ht : 0 < t) (w : Vec) :
    flat (flipFirst p) ht (rotation (flipFirst p) w) (flipFirst x) = flat p ht (rotation p w) x := by
  exact rotation_flip p w ▸ metric_flip p _ _ ht

theorem J_flat (p x : Background.Total) {t : ℝ} (ht : 0 < t) (w : Vec) :
    flat (flipFirst p) ht (J (flipFirst p) w) (flipFirst x) = flat p ht (J p w) x := by
  have he : J (flipFirst p) w = flipFirst (J p w) := by apply Prod.ext <;> simp [J]
  rw [he]; exact metric_flip _ _ _ _

theorem V_flat (p x : Background.Total) {t : ℝ} (ht : 0 < t) (w : Vec) :
    flat (flipFirst p) ht (V (flipFirst p) w) (flipFirst x) = flat p ht (V p w) x := by
  have he : V (flipFirst p) w = flipFirst (V p w) := by apply Prod.ext <;> simp [V]
  rw [he]; exact metric_flip _ _ _ _

theorem variable_V {p : Background.Total} {t : ℝ} (ht : 0 < t) (x : Background.Total) :
    flat p ht (V p (-p.1 + p.2)) x = -flat p ht (V p (p.1+p.2)) x := by
  have he : V p (-p.1+p.2) = -V p (p.1+p.2) := by
    apply Prod.ext <;> simp [V]
  exact he ▸ flat_neg _ _ _ _

theorem channelA_odd (p X Y : Background.Total) {t : ℝ} (ht : 0 < t) :
    tensorA (flipFirst p) ht (flipFirst X) (flipFirst Y) = -tensorA p ht X Y := by
  simp only [tensorA, sym_apply, LinearMap.add_apply, LinearMap.smul_apply, fst_flip, snd_flip,
    V_flat, K_flat, J_flat, variable_V ht, smul_eq_mul]
  ring

theorem channelB_even (p X Y : Background.Total) {t : ℝ} (ht : 0 < t) :
    tensorB (flipFirst p) ht (flipFirst X) (flipFirst Y) = tensorB p ht X Y := by
  have h₁ : -p.1 + p.2 = p.2 - p.1 := by abel
  have h₂ : p.2 - -p.1 = p.1 + p.2 := by abel
  simp only [tensorB, sym_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    fst_flip, snd_flip, V_flat, K_flat, J_flat, variable_V ht, neg_dotProduct, smul_eq_mul]
  rw [h₁, h₂]
  ring

end Petersen.Antipodal
