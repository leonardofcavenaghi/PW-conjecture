import Petersen.Statement
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize

/-! # Extension of equatorial data (Lemma 7.1)

Longitude projection is smooth off the poles. A fixed smooth cutoff allows
pullback by both longitude projections to extend smoothly across the poles.
The extension is constant in the two latitude variables near the equator.
-/

noncomputable section
open Manifold Filter
open scoped ContDiff Topology

namespace Petersen.TorusExtension

abbrev Torus := Circle × Circle
abbrev torusModel := (𝓡 1).prod (𝓡 1)

private def phase (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else
    ⟨NormedSpace.normalize z, by change NormedSpace.normalize z ∈ Metric.sphere 0 1; simp [hz]⟩

private theorem phase_smooth {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ phase z := by
  let U : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
  let hmem (w : U) : (w : ℂ) ≠ 0 := w.2
  let hnorm (w : U) : NormedSpace.normalize (w:ℂ) ∈ Metric.sphere 0 1 := by
    simp [NormedSpace.norm_normalize, hmem]
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : U => NormedSpace.normalize (w:ℂ)) := by
    intro w
    apply contMDiffAt_subtype_iff.mpr
    apply ContDiffAt.contMDiffAt
    exact (((contDiffAt_norm ℝ (hmem w)).inv (norm_ne_zero_iff.mpr (hmem w))).smul contDiffAt_id)
  have hphase : (fun w : U => phase (w:ℂ)) = Set.codRestrict _ _ hnorm := by
    funext w
    apply Subtype.ext
    simp [phase,hmem,Set.codRestrict]
  letI := finrank_real_complex_fact'
  apply (contMDiffAt_subtype_iff (x := (⟨z,hz⟩ : U))).mp
  rw [hphase]
  exact (hs.codRestrict_sphere (n := 1) hnorm) _

private def cutoff (z : ℂ) : ℝ := Real.smoothTransition (4 * ‖z‖ ^ 2 - 1)

private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).sub contDiff_const)

private theorem cutoff_zero_near : cutoff =ᶠ[𝓝 0] (fun _ => 0) := by
  have h : ∀ᶠ z : ℂ in 𝓝 0, 4 * ‖z‖ ^ 2 - 1 < 0 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by norm_num)
  exact h.mono fun z hz => Real.smoothTransition.zero_of_nonpos hz.le

private theorem cutoff_one {z : ℂ} (h : 1/2 ≤ ‖z‖^2) : cutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private def ambient (g : Torus → ℝ) (z : ℂ × ℂ) : ℝ :=
  cutoff z.1 * cutoff z.2 * g (phase z.1, phase z.2)

private theorem ambient_smooth {g : Torus → ℝ} (hg : ContMDiff torusModel 𝓘(ℝ) ∞ g) :
    ContMDiff (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ) ∞ (ambient g) := by
  intro z
  by_cases h₁ : z.1 = 0
  · have h := (continuous_fst.tendsto z).eventually (h₁ ▸ cutoff_zero_near)
    exact (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (h.mono fun z hz => by simp [ambient,hz])
  by_cases h₂ : z.2 = 0
  · have h := (continuous_snd.tendsto z).eventually (h₂ ▸ cutoff_zero_near)
    exact (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (h.mono fun z hz => by simp [ambient,hz])
  exact ((cutoff_smooth.contMDiff.comp contMDiff_fst).contMDiffAt.mul
    (cutoff_smooth.contMDiff.comp contMDiff_snd).contMDiffAt).mul <|
    hg.contMDiffAt.comp z (((phase_smooth h₁).comp z contMDiffAt_fst).prodMk
      ((phase_smooth h₂).comp z contMDiffAt_snd))

/-- Complex xy-coordinate of a point of the sphere. -/
def xy (p : Sphere₂) : ℂ := ⟨p.val 0, p.val 1⟩

private theorem xy_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,ℂ) ∞ xy := by
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have hcoord (i : Fin 3) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun p : Sphere₂ => p.val i) :=
    (EuclideanSpace.proj i).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hcomplex : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (⟨x.1,x.2⟩ : ℂ)) := Complex.equivRealProdCLM.symm.contDiff
  exact (hcomplex.contMDiff.comp ((hcoord 0).prodMk_space (hcoord 1)))

/-- A single linear operator extending smooth equatorial data. -/
def extend (g : Torus → ℝ) (p : Total) : ℝ := ambient g (xy p.1, xy p.2)

theorem extend_smooth {g : Torus → ℝ} (hg : ContMDiff torusModel 𝓘(ℝ) ∞ g) :
    ContMDiff totalModel 𝓘(ℝ) ∞ (extend g) :=
  (ambient_smooth hg).comp (xy_smooth.prodMap xy_smooth)


/-- The extension is linear in the function prescribed on the torus. -/
def extensionOperator : (Torus → ℝ) →ₗ[ℝ] (Total → ℝ) where
  toFun := extend
  map_add' f g := by ext p; simp [extend, ambient, mul_add]
  map_smul' r f := by ext p; simp [extend, ambient]; ring

/-- Standard meridian at longitude `u`, parametrized by signed latitude `s`. -/
def meridian (u : Circle) (s : ℝ) : Sphere₂ :=
  ⟨WithLp.toLp 2 ![Real.cos s * (u:ℂ).re, Real.cos s * (u:ℂ).im, Real.sin s], by
    have hc := Complex.sq_norm (u : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at hc
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Real.norm_eq_abs, sq_abs]
    convert Real.sqrt_one using 2
    change (Real.cos s * (u:ℂ).re)^2 + (Real.cos s * (u:ℂ).im)^2 + Real.sin s^2 = 1
    nlinarith only [Real.sin_sq_add_cos_sq s,
      congrArg (fun x : ℝ => Real.cos s ^ 2 * x) hc]⟩

private theorem xy_meridian (u : Circle) (s : ℝ) :
    xy (meridian u s) = Real.cos s • (u : ℂ) := by
  apply Complex.ext
  · rw [Complex.smul_re]; rfl
  · rw [Complex.smul_im]; rfl

private theorem phase_pos_smul (r : ℝ) (hr : 0 < r) (u : Circle) :
    phase (r • (u:ℂ)) = u := by
  apply Subtype.ext
  have h : r • (u : ℂ) ≠ 0 := smul_ne_zero hr.ne' (Circle.coe_ne_zero _)
  simp only [phase, dif_neg h, NormedSpace.normalize_smul_of_pos hr,
    NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe u)]

private theorem cutoff_phase_meridian (u : Circle) :
    ∀ᶠ s : ℝ in 𝓝 0,
      cutoff (xy (meridian u s)) = 1 ∧ phase (xy (meridian u s)) = u := by
  have hc : ∀ᶠ s : ℝ in 𝓝 0, (0:ℝ) < Real.cos s :=
    (isOpen_lt continuous_const Real.continuous_cos).mem_nhds (by simp)
  have hcsq : ∀ᶠ s : ℝ in 𝓝 0, (1/2:ℝ) < Real.cos s ^ 2 :=
    (isOpen_lt continuous_const (Real.continuous_cos.pow 2)).mem_nhds (by norm_num)
  filter_upwards [hc, hcsq] with s hs hs'
  rw [xy_meridian]
  exact ⟨cutoff_one (by simpa only [norm_smul_of_nonneg hs.le, Circle.norm_coe, mul_one] using hs'.le), phase_pos_smul _ hs _⟩

/-- Near any fixed pair of longitudes, the extension is independent of both latitudes. -/
theorem extend_along_meridians (g : Torus → ℝ) (q : Torus) :
    (fun s : ℝ × ℝ => extend g (meridian q.1 s.1, meridian q.2 s.2)) =ᶠ[𝓝 0]
      (fun _ => g q) := by
  have h₁ := (continuous_fst.tendsto (0 : ℝ × ℝ)).eventually (cutoff_phase_meridian q.1)
  have h₂ := (continuous_snd.tendsto (0 : ℝ × ℝ)).eventually (cutoff_phase_meridian q.2)
  filter_upwards [h₁,h₂] with s hs₁ hs₂
  simp [extend,ambient,hs₁.1,hs₁.2,hs₂.1,hs₂.2]

/-- The extension restricts to the original function on the product of equators. -/
theorem restrict_extend (g : Torus → ℝ) (q : Torus) :
    extend g (meridian q.1 0, meridian q.2 0) = g q :=
  (extend_along_meridians g q).eq_of_nhds

/-- The differential in the two normal latitude variables vanishes at the equatorial torus. -/
theorem normal_derivative_extend (g : Torus → ℝ) (q : Torus) :
    fderiv ℝ (fun s : ℝ × ℝ => extend g (meridian q.1 s.1, meridian q.2 s.2)) 0 = 0 :=
  (extend_along_meridians g q).fderiv_eq.trans (fderiv_const_apply _)


/-- These longitude coordinates cover exactly the equatorial great circle. -/
theorem range_equator :
    Set.range (fun u : Circle => meridian u 0) = {p : Sphere₂ | p.val 2 = 0} := by
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    change Real.sin 0 = 0
    exact Real.sin_zero
  · intro hp
    change p.val 2 = 0 at hp
    have hnorm : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    have hsq := EuclideanSpace.norm_sq_eq p.val
    rw [hnorm,one_pow,Fin.sum_univ_three,hp] at hsq
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.norm_eq_abs, sq_abs] at hsq
    have hxy : ‖xy p‖ = 1 := by
      have hs := Complex.sq_norm (xy p)
      rw [Complex.normSq_apply] at hs
      change ‖xy p‖ ^ 2 = p.val 0 * p.val 0 + p.val 1 * p.val 1 at hs
      nlinarith [norm_nonneg (xy p)]
    refine ⟨⟨xy p, ?_⟩, ?_⟩
    · change xy p ∈ Metric.sphere 0 1
      exact mem_sphere_zero_iff_norm.mpr hxy
    · apply Subtype.ext
      ext i
      fin_cases i <;> simp [meridian,xy,hp, Matrix.cons_val_two]

end Petersen.TorusExtension
