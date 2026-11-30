import Petersen.AmplitudeDeformation
import Petersen.CompactFamilyCurvature

/-! # A finite collection of unconstrained perturbations of the Cheeger metric -/

noncomputable section
open Filter Set Topology Manifold
open scoped ContDiff
namespace Petersen.GaugeComparison
open MetricFamily Background
local notation "T" => Background.Total
abbrev AmbientBilinear := T →L[ℝ] T →L[ℝ] ℝ

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
private theorem eventually_positive {G : A × T → AmbientBilinear} (hG : Continuous G)
    {t : ℝ} (ht : 0<t) (h₀ : ∀ p, G (0,p) = Cheeger.ambientForm t p) :
    ∀ᶠ q in 𝓝 0, ∀ (p : Petersen.Total) (X : T), X≠0 → 0<G (q,Cheeger.ambientPoint p) X X := by
  let S := (univ : Set Petersen.Total) ×ˢ Metric.sphere (0:T) 1
  let eval (z : A × (Petersen.Total × T)) := G (z.1,Cheeger.ambientPoint z.2.1) z.2.2 z.2.2
  have hc : Continuous eval := ((hG.comp (continuous_fst.prodMk (Cheeger.ambientPoint_smooth.continuous.comp (continuous_fst.comp continuous_snd)))).clm_apply
      (continuous_snd.comp continuous_snd)).clm_apply (continuous_snd.comp continuous_snd)
  have hpos : ∀ᶠ q in 𝓝 (0:A), ∀ v∈S, 0<eval (q,v) := by
    apply (isCompact_univ.prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually
    intro v hv; apply (isOpen_lt continuous_const hc).mem_nhds
    change 0 < G (0,_) v.2 v.2
    rw [h₀,Cheeger.ambientForm_apply ht]; apply metric_positive
    intro he; have h := hv.2; simp [he] at h
  filter_upwards [hpos] with q hq p X hx
  have hn := norm_pos_iff.mpr hx
  have h := hq (p,‖X‖⁻¹ • X) ⟨mem_univ _,by simp [norm_smul,inv_mul_cancel₀ hn.ne']⟩
  change 0 < G (q,_) (‖X‖⁻¹ • X) (‖X‖⁻¹ • X) at h
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (inv_nonneg.mpr hn.le)) (inv_nonneg.mpr hn.le)

/-- Every smooth symmetric ambient family with Cheeger initial value gives
an actual jointly chart-regular family on both spheres, realizing the original
parameters on a single neighborhood of zero. No submersion condition is imposed. -/
theorem realize_ambient_family {G : A × T → AmbientBilinear} (hG : ContDiff ℝ ∞ G)
    (hS : ∀ a p u v, G (a,p) u v=G (a,p) v u) {t : ℝ} (ht : 0<t) (h₀ : ∀ p, G (0,p) = Cheeger.ambientForm t p) :
    ∃ g : A → TotalMetric, (∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y = G (q,Cheeger.ambientPoint p) (Cheeger.ambientD p X) (Cheeger.ambientD p Y)) ∧
      (∀ p X Y,(g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) ∧
      ∀ r : E₄ → Petersen.Total, ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r →
        ∃ M : A × E₄ → Form, ContDiff ℝ ∞ M ∧ ∀ q, parameterSlice M q=paramTensor (g q) r := by
  obtain ⟨σ,hσ,hid,hpos⟩ := bounded_parameters (eventually_positive hG.continuous ht h₀)
  let B (q : A) (p : Petersen.Total) := G (σ q,Cheeger.ambientPoint p)
  let D (q : A) (p : Petersen.Total) := pullbackPair (E:=E₄) (B q p) (Cheeger.ambientD p)
  have hp (q : A) (p : Petersen.Total) (X : E₄) (hx : X≠0) : 0 < D q p X X :=
    hpos q p _ (fun he => hx (Cheeger.ambientD_injective p (he.trans (map_zero _).symm)))
  let g : A → TotalMetric := fun q =>
    { inner := D q
      symm := fun p X Y => hS _ _ _ _
      pos := hp q
      isVonNBounded := fun p => bounded_unit_quad (E:=E₄) _ (hp q p)
      contMDiff := by
        have hh : ContMDiff totalModel 𝓘(ℝ,AmbientBilinear) ∞ (B q) :=
          hG.contMDiff.comp (contMDiff_const.prodMk_space Cheeger.ambientPoint_smooth)
        simpa only [D,←Cheeger.ambientD_eq] using contMDiff_pullback_pair Cheeger.ambientPoint_smooth hh }
  refine ⟨g,?_,?_,?_⟩
  · filter_upwards [hid] with q hq p X Y; change G (σ q,_) _ _=G (q,_) _ _; rw [show σ q=q from hq]; rfl
  · intro p X Y
    change G (σ 0,_) _ _ = Cheeger.ambientForm t _ _ _
    rw [show σ 0=0 from hid.eq_of_nhds,h₀]
  · intro r hr
    let P := Cheeger.ambientPoint ∘ r
    have hP : ContDiff ℝ ∞ P := contMDiff_iff_contDiff.mp (Cheeger.ambientPoint_smooth.comp hr)
    let Z := fderiv ℝ P
    have hZ : ContDiff ℝ ∞ Z := hP.fderiv_right (m:=∞) (by simp)
    let M (z : A × E₄) := (B z.1 (r z.2)).bilinearComp (Z z.2) (Z z.2)
    have hB : ContDiff ℝ ∞ (fun z : A × E₄ => B z.1 (r z.2)) := hG.comp ((hσ.comp contDiff_fst).prodMk (hP.comp contDiff_snd))
    refine ⟨M,?_,?_⟩
    · apply (contDiff_clm_apply_iff (𝕜:=ℝ)).mpr; intro U
      apply (contDiff_clm_apply_iff (𝕜:=ℝ)).mpr; intro W
      exact (hB.clm_apply ((hZ.comp contDiff_snd).clm_apply (contDiff_const (c:=U)))).clm_apply ((hZ.comp contDiff_snd).clm_apply (contDiff_const (c:=W)))
    · intro q; funext x U W
      have he := mfderiv_comp x (Cheeger.ambientPoint_smooth.mdifferentiable (by simp) (r x)) (hr.mdifferentiable (by simp) x)
      rw [mfderiv_eq_fderiv,Cheeger.ambientD_eq] at he
      change B q (r x) (Z x U) (Z x W) = _
      rw [show Z x = (Cheeger.ambientD (r x)).comp (mfderiv 𝓘(ℝ,E₄) totalModel r x) from he]; rfl

/-- The finite-dimensional ambient test family used to polarize the actual
reduced quadratic form smoothly across the exceptional flags. -/
theorem unconstrained_linear_family {n : ℕ} {t : ℝ} (ht : 0<t) (H : Fin n → T → AmbientBilinear)
    (hs : ∀ i, ContDiff ℝ ∞ (H i)) (hS : ∀ i p u v, H i p u v = H i p v u) :
    ∃ g : (Fin n → ℝ) → TotalMetric,
      (∀ᶠ q in 𝓝 0,∀ p X Y,(g q).inner p X Y =
        let P := Cheeger.ambientPoint p; let U := Cheeger.ambientD p X; let V := Cheeger.ambientD p Y
        metric P ht U V + ∑ i, q i*H i P U V) ∧
      (∀ p X Y,(g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) ∧
      ∀ r : E₄ → Petersen.Total, ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r →
        ∃ M : (Fin n → ℝ) × E₄ → Form, ContDiff ℝ ∞ M ∧ ∀ q, parameterSlice M q=paramTensor (g q) r := by
  let G (z : (Fin n→ℝ) × T) := Cheeger.ambientForm t z.2 + ∑ i, z.1 i • H i z.2
  have hG : ContDiff ℝ ∞ G := by
    apply ((contMDiff_iff_contDiff.mp (Cheeger.ambientForm_smooth ht)).comp contDiff_snd).add
    apply ContDiff.sum; intro i _; exact (by fun_prop : ContDiff ℝ ∞ (fun z : (Fin n→ℝ) × T => z.1 i)).smul ((hs i).comp contDiff_snd)
  have he (z : (Fin n→ℝ) × T) (u v : T) : G z u v=metric z.2 ht u v + ∑ i, z.1 i* H i z.2 u v := by
    simp [G,ContinuousLinearMap.sum_apply,Cheeger.ambientForm_apply ht]
  obtain ⟨g,h,h₀,hreg⟩ := realize_ambient_family hG (fun a p u v => by simp only [he,hS _ p u v,metric_symmetric p ht u v]) ht (fun p => by simp [G])
  exact ⟨g,h.mono (fun q e p X Y => (e p X Y).trans (he _ _ _)),h₀,hreg⟩

end Petersen.GaugeComparison
