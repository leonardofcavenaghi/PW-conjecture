import Petersen.BackgroundTimeBound

/-! # Joint smoothness in positive Cheeger time, base point and tangent plane -/

noncomputable section
namespace Petersen.BackgroundTime
open BackgroundCurvature Manifold Matrix
open Certificate.BackgroundJets (dot3 axisCorrection)
open scoped Matrix ContDiff

local notation "V" => Background.Vec
local notation "T" => Background.Total

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {z : F}

attribute [local fun_prop] BackgroundCurvature.smoothDot BackgroundCurvature.smoothCross BackgroundCurvature.smoothMomentum

private theorem vertical_smooth {t : F → ℝ} {p x y : F → T} (ht : ContDiffAt ℝ ∞ t z)
    (hp : ContDiffAt ℝ ∞ p z) (hx : ContDiffAt ℝ ∞ x z) (hy : ContDiffAt ℝ ∞ y z) :
    ContDiffAt ℝ ∞ (fun r => verticalTerm (t r) (p r) (x r) (y r)) z := by
  unfold verticalTerm
  fun_prop

private theorem energy_smooth {w : F → ℝ} {p x y : F → T} (hw : ContDiffAt ℝ ∞ w z)
    (hp : ContDiffAt ℝ ∞ p z) (hx : ContDiffAt ℝ ∞ x z) (hy : ContDiffAt ℝ ∞ y z) :
    ContDiffAt ℝ ∞ (fun r => Background.bracketEnergy (p r) (x r) (y r) (w r)) z := by
  unfold Background.bracketEnergy
  fun_prop

attribute [local fun_prop] vertical_smooth energy_smooth

theorem ambientNumerator_smooth {a : F → ℝ} {p x y : F → T} (ha : ContDiffAt ℝ ∞ a z)
    (hp : ContDiffAt ℝ ∞ p z) (hx : ContDiffAt ℝ ∞ x z) (hy : ContDiffAt ℝ ∞ y z)
    (ha₀ : 1<a z) (h₁ : (p z).1 ⬝ᵥ (p z).1=1) (h₂ : (p z).2 ⬝ᵥ (p z).2=1) :
    ContDiffAt ℝ ∞ (fun r => ambientNumerator (a r) (p r) (x r) (y r)) z := by
  have h₀ : a z-1 ≠ 0 := by linarith
  have hA : a z+1 ≠ 0 := by linarith
  have hd : a z*a z-((p z).1 ⬝ᵥ (p z).2)*((p z).1 ⬝ᵥ (p z).2) ≠ 0 := by
    apply (denom_pos ha₀ _).ne'
    have h := Background.lengthSq_nonneg ((p z).1 ⨯₃ (p z).2)
    rw [Background.lengthSq,cross_dot_cross,h₁,h₂,dotProduct_comm (p z).2 (p z).1] at h
    linarith
  have hdot (u v : V) : dot3 u v = u ⬝ᵥ v := by simp [dot3,Matrix.vec3_dotProduct]
  simp only [ambientNumerator,axisPairAt,axisCorrection,hdot,time]
  fun_prop (disch := assumption)

private theorem flat_smooth {t : F → ℝ} (ht : ∀ r, 0<t r)
    {p x : F → T} (hτ : ContDiffAt ℝ ∞ t z) (hp : ContDiffAt ℝ ∞ p z) (hx : ContDiffAt ℝ ∞ x z) :
    ContDiffAt ℝ ∞ (fun r => (Background.cometricEquiv (p r) (ht r)).symm (x r)) z := by
  let G (r : F) := (Background.cometricEquiv (p r) (ht r)).toContinuousLinearEquiv
  have he : (fun r => (G r).toContinuousLinearMap) = fun r => ContinuousLinearMap.id ℝ T +
      t r • (Cheeger.rotationL (p r)).comp (Cheeger.momentumL (p r)) := by
    funext r
    ext v i <;> rfl
  have hs : ContDiffAt ℝ ∞ (fun r => (G r).toContinuousLinearMap) z := by
    rw [he]
    exact contDiffAt_const.add (hτ.smul ((Cheeger.rotationL.contDiff.contDiffAt.comp z hp).clm_comp
      (Cheeger.momentumL.contDiff.contDiffAt.comp z hp)))
  have hi := (contDiffAt_map_inverse (n:=∞) (G z)).comp z hs
  simpa only [Function.comp_apply,ContinuousLinearMap.inverse_equiv] using hi.clm_apply hx

open Bundle in
/-- The curvature of the actual metric varies smoothly even where the
two sphere points are equal or antipodal. -/
theorem intrinsic_smooth {t : F → ℝ} (ht : ∀ r, 0<t r) (hτ : ContDiffAt ℝ ∞ t z)
    {p : F → Petersen.Total} {X Y : F → E₄}
    (hX : ContMDiffAt 𝓘(ℝ,F) totalModel.tangent ∞
      (fun r => TotalSpace.mk' E₄ (E := TangentSpace totalModel) (p r) (X r)) z)
    (hY : ContMDiffAt 𝓘(ℝ,F) totalModel.tangent ∞
      (fun r => TotalSpace.mk' E₄ (E := TangentSpace totalModel) (p r) (Y r)) z) :
    ContDiffAt ℝ ∞ (fun r => curvatureNumerator (Cheeger.totalMetric (ht r)) (p r) (X r) (Y r)) z := by
  have hp : ContDiffAt ℝ ∞ (fun r => Cheeger.ambientPoint (p r)) z :=
    contMDiffAt_iff_contDiffAt.mp (Cheeger.ambientPoint_smooth.contMDiffAt.comp z (contMDiffAt_totalSpace.mp hX).1)
  have hD (U : F → E₄) (hU : ContMDiffAt 𝓘(ℝ,F) totalModel.tangent ∞
      (fun r => TotalSpace.mk' E₄ (E := TangentSpace totalModel) (p r) (U r)) z) :
      ContDiffAt ℝ ∞ (fun r => Cheeger.ambientD (p r) (U r)) z := by
    have h := (Cheeger.ambientPoint_smooth.contMDiff_tangentMap (m:=∞) (by simp)).contMDiffAt.comp z hU
    have h₂ := (contMDiffAt_totalSpace.mp h).2
    simp only [trivializationAt_model_space_apply,Function.comp_apply,tangentMap,Cheeger.ambientD_eq] at h₂
    exact contMDiffAt_iff_contDiffAt.mp h₂
  simp_rw [intrinsic_eq_ambient_time]
  apply ambientNumerator_smooth (contDiffAt_const.add (hτ.inv (ht z).ne')) hp
    (flat_smooth ht hτ hp (hD X hX)) (flat_smooth ht hτ hp (hD Y hY)) _
    (Cheeger.point_unit (p z).1) (Cheeger.point_unit (p z).2)
  linarith [inv_pos.mpr (ht z)]

end Petersen.BackgroundTime
