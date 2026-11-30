import Petersen.RotationPullback

/-! # Metric expansion for the actual diagonal rotation

We use the exponential of the cross-product operator on both sphere factors.
Its preservation of the Cheeger pairing follows from the rotation invariance
of the round pairing and the cometric.
-/

noncomputable section
open Matrix NormedSpace
open scoped Matrix ContDiff
namespace Petersen.RotationExpansion
open Background
local notation "V" => Background.Vec
local notation "T" => Background.Total
local notation "EndV" => V →L[ℝ] V
local notation "EndT" => T →L[ℝ] T

/-- Matrix of the infinitesimal rotation in Cartesian coordinates. -/
def hat : V →L[ℝ] EndV := (crossProduct : V →ₗ[ℝ] V →ₗ[ℝ] V).toContinuousBilinearMap

def diagonal : EndV →ₐ[ℝ] EndT where
  toFun R := R.prodMap R
  map_one' := ContinuousLinearMap.ext fun _ => rfl
  map_mul' _ _ := ContinuousLinearMap.ext fun _ => rfl
  map_zero' := ContinuousLinearMap.ext fun _ => rfl
  map_add' _ _ := ContinuousLinearMap.ext fun _ => rfl
  commutes' _ := ContinuousLinearMap.ext fun _ => rfl

/-- The representation of the rotation algebra on the two sphere factors. -/
def generator : V →L[ℝ] EndT := diagonal.toLinearMap.toContinuousLinearMap.comp hat

@[simp] theorem generator_apply (w : V) (p : T) : generator w p = rotation p w := rfl

theorem generator_bracket (u v : V) : generator u * generator v - generator v * generator u =
    generator (u ⨯₃ v) := by
  apply ContinuousLinearMap.ext
  intro p
  exact Prod.ext (cross_cross u v p.1).symm (cross_cross u v p.2).symm

private theorem skew_hat (w x y : V) : (hat w x) ⬝ᵥ y + x ⬝ᵥ (hat w y) = 0 := by
  change (w ⨯₃ x) ⬝ᵥ y + x ⬝ᵥ (w ⨯₃ y) = 0
  rw [dotProduct_comm _ y,triple_product_permutation y w x,triple_product_permutation w x y,
    ← cross_anticomm w y,dotProduct_neg,neg_add_cancel]

/-- The exponential of a cross-product operator is orthogonal for every real parameter. -/
theorem dot_rotation (w x y : V) (s : ℝ) :
    (exp (s • hat w) x) ⬝ᵥ (exp (s • hat w) y) = x ⬝ᵥ y := by
  let R := fun s : ℝ => exp (s • hat w)
  have hd (z : V) (t : ℝ) : HasDerivAt (fun t => R t z) (hat w (R t z)) t := by
    simpa [R] using ((hasDerivAt_exp_smul_const' (hat w) t).clm_apply (hasDerivAt_const t z))
  let F := fun t : ℝ => (R t x) ⬝ᵥ (R t y)
  have h (t : ℝ) : HasDerivAt F 0 t := by
    have q := (Cheeger.dotB.hasFDerivAt.comp_hasDerivAt t (hd x t)).clm_apply (hd y t)
    change HasDerivAt F ((hat w (R t x)) ⬝ᵥ (R t y) + (R t x) ⬝ᵥ (hat w (R t y))) t at q
    rwa [skew_hat] at q
  simpa [F,R] using is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) s 0

private theorem triple_natural (R : EndV) (hR : ∀ x y, R x ⬝ᵥ R y = x ⬝ᵥ y) (x y z : V) :
    (R x ⨯₃ R y) ⨯₃ R z = R ((x ⨯₃ y) ⨯₃ z) := by
  simp [cross_cross_eq_smul_sub_smul,hR]

private theorem cometric_diagonal (R : EndV) (hR : ∀ x y, R x ⬝ᵥ R y = x ⬝ᵥ y)
    (p v : T) (t : ℝ) :
    cometricHalf (diagonal R p) t (diagonal R v) = diagonal R (cometricHalf p t v) := by
  have h (z : V) : ((R p.1 ⨯₃ R v.1) + (R p.2 ⨯₃ R v.2)) ⨯₃ R z =
      R (((p.1 ⨯₃ v.1) + (p.2 ⨯₃ v.2)) ⨯₃ z) := by
    simp only [map_add, LinearMap.add_apply, triple_natural R hR]
  apply Prod.ext
  · change R v.1 + t • (((R p.1 ⨯₃ R v.1) + (R p.2 ⨯₃ R v.2)) ⨯₃ R p.1) = R (v.1+t • _)
    rw [h,R.map_add,R.map_smul]; rfl
  · change R v.2 + t • (((R p.1 ⨯₃ R v.1) + (R p.2 ⨯₃ R v.2)) ⨯₃ R p.2) = R (v.2+t • _)
    rw [h,R.map_add,R.map_smul]; rfl

theorem metric_diagonal (R : EndV) (hR : ∀ x y, R x ⬝ᵥ R y = x ⬝ᵥ y)
    (p v z : T) {t : ℝ} (ht : 0 < t) :
    metric (diagonal R p) ht (diagonal R v) (diagonal R z) = metric p ht v z := by
  obtain ⟨u,rfl⟩ := (cometricEquiv p ht).surjective v
  rw [cometricEquiv_apply, ← cometric_diagonal R hR, ← cometricEquiv_apply _ ht, ← cometricEquiv_apply _ ht]
  simp only [metric,LinearEquiv.symm_apply_apply]
  change (R u.1 ⬝ᵥ R z.1 + R u.2 ⬝ᵥ R z.2)/2 = _
  rw [hR,hR]; rfl

theorem exp_generator (w : V) (s : ℝ) : exp (s • generator w) = diagonal (exp (s • hat w)) := by
  rw [map_exp_of_mem_ball (𝕂 := ℝ) diagonal diagonal.toLinearMap.continuous_of_finiteDimensional _ (by simp [expSeries_radius_eq_top]),map_smul]
  rfl

theorem metric_rotation (w : V) (s : ℝ) (p X Y : T) {t : ℝ} (ht : 0<t) :
    metric (exp (s • generator w) p) ht (exp (s • generator w) X) (exp (s • generator w) Y) =
      metric p ht X Y := by
  rw [exp_generator]
  exact metric_diagonal _ (fun x y => dot_rotation w x y s) p X Y ht


/-- The exponent used in the paper, with its factor of one half. -/
def axisField (L : T → V) (p : T) : EndT := (1/2:ℝ) • generator (L p)

/-- Pullback of the background Cheeger tensor by the variable rotation. -/
def pullback (L : T → V) {t : ℝ} (ht : 0 < t) (p X Y : T) (s : ℝ) : ℝ :=
  metric (act (axisField L) s p) ht (fderiv ℝ (act (axisField L) s) p X)
    (fderiv ℝ (act (axisField L) s) p Y)

private theorem half_bracket (v w : V) :
    ((1/2:ℝ) • generator v) * ((1/2:ℝ) • generator w) -
      ((1/2:ℝ) • generator w) * ((1/2:ℝ) • generator v) =
      (1/4:ℝ) • generator (v ⨯₃ w) := by
  rw [← generator_bracket,smul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_smul,smul_smul]
  norm_num

theorem pullback_coefficients {L : T → V} {p : T} (hL : DifferentiableAt ℝ L p) (X Y : T)
    {t : ℝ} (ht : 0<t) :
    let DX := fderiv ℝ L p X
    let DY := fderiv ℝ L p Y
    deriv (pullback L ht p X Y) 0 =
      (metric p ht (rotation p DX) Y + metric p ht X (rotation p DY))/2 ∧
    iteratedDeriv 2 (pullback L ht p X Y) 0 / 2 =
      metric p ht (rotation p DX) (rotation p DY)/4 +
      (metric p ht (rotation p (DX ⨯₃ L p)) Y + metric p ht X (rotation p (DY ⨯₃ L p)))/8 := by
  let D := fderiv ℝ (axisField L) p
  have hF : HasFDerivAt (axisField L) ((1/2:ℝ) • generator.comp (fderiv ℝ L p)) p := by
    simpa only [axisField, Pi.smul_def, Function.comp_def] using
      (generator.hasFDerivAt.comp p hL.hasFDerivAt).const_smul (1/2:ℝ)
  have hD (Z : T) : D Z = (1/2:ℝ) • generator (fderiv ℝ L p Z) :=
    congrArg (fun d : T →L[ℝ] EndT => d Z) hF.fderiv
  have heq : pullback L ht p X Y = fun s =>
      Cheeger.ambientForm t p (translated (axisField L p) (D X) p X s) (translated (axisField L p) (D Y) p Y s) := by
    funext s
    rw [pullback,fderiv_act hF.differentiableAt,fderiv_act hF.differentiableAt,Cheeger.ambientForm_apply ht]
    change metric (exp (s • ((1/2:ℝ) • generator (L p))) p) ht
      (exp (s • ((1/2:ℝ) • generator (L p))) _) (exp (s • ((1/2:ℝ) • generator (L p))) _) = _
    simp only [smul_smul]
    exact metric_rotation _ _ _ _ _ ht
  rw [heq]
  have h := translated_metric_coefficients (Cheeger.ambientForm t p) p X Y (axisField L p) (D X) (D Y)
  dsimp only at h ⊢
  rw [h.1,h.2]
  simp only [← Cheeger.ambientForm_apply ht,hD,axisField,half_bracket,ContinuousLinearMap.smul_apply,
    generator_apply,map_smul,smul_eq_mul]
  constructor <;> ring

end Petersen.RotationExpansion
