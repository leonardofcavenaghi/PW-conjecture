import Petersen.BackgroundMetric
import Petersen.MetricPullback
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! # The smooth Cheeger submersion (Lemma 2.1)

Construct the metrics as pullbacks along the sphere inclusions. In Cartesian
coordinates the cometric and the momentum map depend polynomially on the
positions. Inversion on the open set of invertible operators is smooth.
-/

noncomputable section
namespace Petersen.Cheeger

open Manifold Bundle Matrix ContinuousLinearMap
open scoped Matrix ContDiff EuclideanSpace

theorem point_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,Background.Vec) ∞ point :=
  coords.toContinuousLinearMap.contMDiff.comp contMDiff_coe_sphere

theorem sphereDifferential_eq (p : Sphere₂) :
    mfderiv (𝓡 2) 𝓘(ℝ,Background.Vec) point p = sphereDifferential p :=
  (coords.toContinuousLinearMap.hasMFDerivAt.comp p
    ((contMDiff_coe_sphere (n := 2) (m := ∞) p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

theorem ambientPoint_smooth : ContMDiff totalModel 𝓘(ℝ,Background.Total) ∞ ambientPoint :=
  (point_smooth.comp contMDiff_fst).prodMk_space (point_smooth.comp contMDiff_snd)

theorem ambientD_eq (p : Total) :
    mfderiv totalModel 𝓘(ℝ,Background.Total) ambientPoint p = ambientD p := by
  have hf := ((point_smooth p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_fst p (I := 𝓡 2) (I' := 𝓡 2))
  have hs := ((point_smooth p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_snd p (I := 𝓡 2) (I' := 𝓡 2))
  have h : HasMFDerivAt totalModel 𝓘(ℝ,Background.Total) ambientPoint p (ambientD p) := by
    rw [sphereDifferential_eq] at hf hs
    exact ⟨hf.1.prodMk hs.1, hf.2.prodMk hs.2⟩
  exact h.mfderiv

local notation "V" => Background.Vec
local notation "T" => Background.Total

def dotB : V →L[ℝ] V →L[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ).toContinuousBilinearMap

def roundB : T →L[ℝ] T →L[ℝ] ℝ :=
  dotB.bilinearComp (fst ℝ V V) (fst ℝ V V) + dotB.bilinearComp (snd ℝ V V) (snd ℝ V V)

def momentumL : T →L[ℝ] T →L[ℝ] V := LinearMap.toContinuousLinearMap
  { toFun := fun p => (Background.momentum p).toContinuousLinearMap
    map_add' := by
      intro p q
      apply ContinuousLinearMap.ext
      intro x
      change (p.1+q.1) ⨯₃ x.1 + (p.2+q.2) ⨯₃ x.2 = (_ + _) + (_ + _)
      simp [add_assoc, add_left_comm]
    map_smul' := by
      intro c p
      apply ContinuousLinearMap.ext
      intro x
      change (c • p.1) ⨯₃ x.1 + (c • p.2) ⨯₃ x.2 = c • (p.1 ⨯₃ x.1 + p.2 ⨯₃ x.2)
      simp [smul_add] }

def rotationL : T →L[ℝ] V →L[ℝ] T := LinearMap.toContinuousLinearMap
  { toFun := fun p => (Background.rotation p).toContinuousLinearMap
    map_add' := by intro p q; ext w i <;> simp [Background.rotation]
    map_smul' := by intro c p; ext w i <;> simp [Background.rotation] }

/-- The cometric divided by two is `I + t PᵀP`. -/
private def halfSharp (t : ℝ) (p : T) : T →L[ℝ] T :=
  ContinuousLinearMap.id ℝ T + t • (rotationL p).comp (momentumL p)

private theorem halfSharp_smooth (t : ℝ) :
    ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,T →L[ℝ] T) ∞ (halfSharp t) :=
  contMDiff_const.add ((contMDiff_const (I := 𝓘(ℝ,T)) (I' := 𝓘(ℝ)) (c := t)).smul (rotationL.contMDiff.clm_comp momentumL.contMDiff))

private theorem halfSharp_equiv {t : ℝ} (ht : 0 < t) (p : T) :
    halfSharp t p = (Background.cometricEquiv p ht).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext x <;> rfl

def ambientForm (t : ℝ) (p : T) : T →L[ℝ] T →L[ℝ] ℝ :=
  (1/2 : ℝ) • roundB.comp (halfSharp t p).inverse

theorem ambientForm_smooth {t : ℝ} (ht : 0 < t) :
    ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,T →L[ℝ] T →L[ℝ] ℝ) ∞ (ambientForm t) := by
  intro p
  have h : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (halfSharp t p) := by
    rw [halfSharp_equiv ht]
    exact contDiffAt_map_inverse _
  exact (contMDiffAt_const (I := 𝓘(ℝ,T)) (I' := 𝓘(ℝ)) (c := (1/2 : ℝ))).smul ((contMDiffAt_const (c := roundB)).clm_comp
    (h.comp_contMDiffAt (halfSharp_smooth t p)))

theorem ambientForm_apply {t : ℝ} (ht : 0 < t) (p x y : T) :
    ambientForm t p x y = Background.metric p ht x y := by
  simp only [ambientForm, halfSharp_equiv ht, inverse_equiv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  change 1/2 * Background.round ((Background.cometricEquiv p ht).symm x) y = Background.round _ y / 2
  ring

private def totalForm (t : ℝ) (p : Total) :
    TangentSpace totalModel p →L[ℝ] TangentSpace totalModel p →L[ℝ] ℝ :=
  pullbackPair (E := E₄) (ambientForm t (ambientPoint p)) (ambientD p)

private theorem totalForm_apply {t : ℝ} (ht : 0 < t) (p : Total) (v w : TangentSpace totalModel p) :
    totalForm t p v w = totalPair ht p v w := ambientForm_apply ht _ _ _

/-- The metric `g_t` in the manuscript, as a smooth Riemannian metric. -/
def totalMetric {t : ℝ} (ht : 0 < t) : TotalMetric where
  inner := totalForm t
  symm p v w := by simpa only [totalForm_apply ht, totalPair] using
    Background.metric_symmetric (ambientPoint p) ht (ambientD p v) (ambientD p w)
  pos p v hv := (totalForm_apply ht p v v).symm ▸ totalPair_pos ht p v hv
  isVonNBounded p := bounded_unit_quad (E := E₄) _ (fun v hv =>
    (totalForm_apply ht p v v).symm ▸ totalPair_pos ht p v hv)
  contMDiff := by
    simpa only [totalForm, ← ambientD_eq] using
      contMDiff_pullback_pair ambientPoint_smooth ((ambientForm_smooth ht).comp ambientPoint_smooth)

private def baseForm (t : ℝ) (p : Sphere₂) : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ :=
  pullbackPair (E := E₂) ((2*(1+t))⁻¹ • dotB) (sphereDifferential p)

private theorem baseForm_apply (t : ℝ) (p : Sphere₂) (v w : TangentSpace (𝓡 2) p) :
    baseForm t p v w = basePair t p v w := by
  change (2*(1+t))⁻¹ * _ = _ / _
  rw [div_eq_inv_mul]
  rfl

private theorem baseForm_pos {t : ℝ} (ht : 0 < t) (p : Sphere₂) (v : TangentSpace (𝓡 2) p)
    (hv : v ≠ 0) : 0 < baseForm t p v v := by
  rw [baseForm_apply, basePair]
  apply div_pos _ (by linarith)
  have h : sphereDifferential p v ≠ 0 := fun he =>
    hv (sphereDifferential_injective p (he.trans (sphereDifferential p).map_zero.symm))
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h' =>
    h (dotProduct_self_eq_zero.mp h'.symm)

/-- The unit round metric scaled by `1 / (2*(1+t))`. -/
def baseMetric {t : ℝ} (ht : 0 < t) : BaseMetric where
  inner := baseForm t
  symm p x y := by rw [baseForm_apply, baseForm_apply, basePair, basePair, dotProduct_comm]
  pos := baseForm_pos ht
  isVonNBounded p := bounded_unit_quad (E := E₂) _ (baseForm_pos ht p)
  contMDiff := by
    simpa only [baseForm, ← sphereDifferential_eq] using contMDiff_pullback_pair point_smooth
      (contMDiff_const (c := (2*(1+t))⁻¹ • dotB))

theorem totalMetric_inner {t : ℝ} (ht : 0 < t) (p : Total) (v w : TangentSpace totalModel p) :
    (totalMetric ht).inner p v w = totalPair ht p v w := totalForm_apply ht p v w

theorem baseMetric_inner {t : ℝ} (ht : 0 < t) (p : Sphere₂) (v w : TangentSpace (𝓡 2) p) :
    (baseMetric ht).inner p v w = basePair t p v w := baseForm_apply t p v w

theorem horizontal_graph {t : ℝ} (ht : 0 < t) (p : Total) (v : TangentSpace totalModel p) :
    Horizontal (totalMetric ht) p v ↔
      ambientD p v = Background.lift (ambientPoint p) t (sphereDifferential p.1 v.1) := by
  simpa only [Horizontal, totalMetric_inner] using horizontal_iff ht p v

/-- Lemma 2.1 for smooth metrics on the actual manifolds. -/
theorem background_projection {t : ℝ} (ht : 0 < t) :
    ProjectionSubmersion (totalMetric ht) (baseMetric ht) :=
  projection_of_pairings ht _ _ (totalForm_apply ht) (baseForm_apply t)

end Petersen.Cheeger
