import Petersen.ReflectionTensors

/-! # Antipodal covariance of arbitrary normalized diagonal tensors -/

noncomputable section
namespace Petersen.Antipodal
open Matrix Background Perturbation
open scoped Matrix

theorem axial_channels (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (u v : Vec) :
    tensorAWith (flipFirst p) ht u (flipFirst X) (flipFirst Y) = -tensorAWith p ht u X Y ∧
    tensorBWith (flipFirst p) ht v (flipFirst X) (flipFirst Y) = tensorBWith p ht v X Y := by
  have h₁ : -p.1+p.2=p.2-p.1 := by abel
  have h₂ : p.2- -p.1=p.1+p.2 := by abel
  simp only [tensorAWith,tensorBWith,sym_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    fst_flip,snd_flip,V_flat,K_flat,J_flat,variable_V ht,neg_dotProduct,smul_eq_mul]
  rw [h₁,h₂]
  constructor <;> ring

/-- Mixed amplitudes in the uncorrected normalized two-channel test.
Schur assembly uses these entries in the mixed and vertical blocks. -/
def prescribedAB (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) (X Y : Background.Total) :=
  metric p ht X Y+q*(A*tensorAWith p ht w X Y+B*tensorBWith p ht w X Y)

theorem prescribedAB_flip (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) :
    prescribedAB (flipFirst p) ht w A B q (flipFirst X) (flipFirst Y)=prescribedAB p ht w (-A) B q X Y := by
  simp only [prescribedAB,metric_flip, (axial_channels p X Y ht w w).1,(axial_channels p X Y ht w w).2]
  ring

theorem prescribedAB_smul (p X Y : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B q r s : ℝ) :
    prescribedAB p ht w A B q (r • X) (s • Y)=r*s*prescribedAB p ht w A B q X Y := by
  have he : metric p ht (r • X) (s • Y) = r*s*metric p ht X Y := by
    change flat p ht (r • X) (s • Y)=_
    rw [map_smul,smul_eq_mul]
    have ha : flat p ht (r • X) Y=r*metric p ht X Y := by
      change metric p ht (r • X) Y=_
      rw [metric_symmetric p ht (r • X),metric_symmetric p ht X]
      exact (flat p ht Y).map_smul r X
    rw [ha]; ring
  simp only [prescribedAB,he,LinearMap.map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

end Petersen.Antipodal
