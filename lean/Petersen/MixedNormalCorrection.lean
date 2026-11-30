import Petersen.MixedNormalForcing
import Petersen.TorusCorrection

/-! # Mixed torus correction for smooth representatives through exceptional phases -/

noncomputable section
open Manifold Filter Topology Set
open scoped ContDiff
namespace Petersen.MixedHalfTurn
open AngularVariation Perturbation TorusExtension

def genericPhase (v : Angle) : Prop := Real.sin (v.2-v.1) ≠ 0

theorem dense_genericPhase : Dense {v : Angle | genericPhase v} := by
  intro v
  by_cases hv : genericPhase v
  · exact subset_closure hv
  have hz : Real.sin (v.2-v.1) = 0 := Classical.not_not.mp hv
  have hc : Real.cos (v.2-v.1) ≠ 0 := by
    intro h; have he := Real.sin_sq_add_cos_sq (v.2-v.1); simp [hz,h] at he
  have ht : Tendsto (fun x : ℝ => (v.1,v.2+x)) (𝓝[>] 0) (𝓝 v) := by
    have hs : Continuous (fun x : ℝ => (v.1,v.2+x)) := by fun_prop
    simpa using hs.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := (0:ℝ)))
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)), nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos)] with x hx hπ
  change Real.sin ((v.2+x)-v.1) ≠ 0
  rw [show (v.2+x)-v.1=(v.2-v.1)+x by ring,Real.sin_add,hz,zero_mul,zero_add]
  exact mul_ne_zero hc (Real.sin_pos_of_pos_of_lt_pi hx hπ).ne'

/-- The geometrically relevant hypothesis is an identification at sufficiently
small radii for each generic phase. No uniform radius across phases is required. -/
def RepresentsNormal {t : ℝ} (ht : 0<t) (f : Petersen.Total → CorrectionValues)
    (A B : ℝ) (w : Angle) (G : Angle → ℝ) : Prop :=
  ∀ v, genericPhase v → ∀ᶠ r in 𝓝[>] (0:ℝ), normalForcing ht f A B r w v = G v

private theorem generic_translate {v v' : Angle} (h : genericPhase v) (e : Real.sin (v'.2-v'.1)=Real.sin (v.2-v.1)) : genericPhase v' := by unfold genericPhase at *; rwa [e]

/-- Antiperiodicity extends through the diagonal and antipodal phases. -/
theorem representative_half_turn {t : ℝ} {ht : 0<t} {f : Petersen.Total → CorrectionValues} (hf : EquivariantCorrections f)
    {A B : ℝ} {w : Angle} {G : Angle → ℝ} (hG : Continuous G) (hr : RepresentsNormal ht f A B w G) (v : Angle) :
    G (v.1+Real.pi,v.2+Real.pi) = -G v := by
  apply dense_genericPhase.induction (P := fun v => G (v.1+Real.pi,v.2+Real.pi) = -G v) _ _ v
  · intro v hv
    have hv' : genericPhase (v.1+Real.pi,v.2+Real.pi) := generic_translate hv (by dsimp; ring_nf)
    obtain ⟨r,h₁,h₂⟩ := ((hr v hv).and (hr _ hv')).exists
    rw [←h₁,←h₂]; exact normalForcing_half_turn ht hf A B r w v
  · apply isClosed_eq _ hG.neg; exact hG.comp (by fun_prop)

theorem representative_periodic {t : ℝ} {ht : 0<t} {f : Petersen.Total → CorrectionValues} {A B : ℝ} {w : Angle}
    {G : Angle → ℝ} (hG : Continuous G) (hr : RepresentsNormal ht f A B w G) :
    (∀ y, Function.Periodic (fun x => G (x,y)) Fourier.period) ∧ (∀ x, Function.Periodic (fun y => G (x,y)) Fourier.period) := by
  have h (U : Angle → Angle) (hU : Continuous U) (hg : ∀ v, genericPhase v → genericPhase (U v))
      (he : ∀ r v, normalForcing ht f A B r w (U v) = normalForcing ht f A B r w v) (v : Angle) : G (U v)=G v := by
    apply dense_genericPhase.induction (P := fun v => G (U v)=G v) _ (isClosed_eq (hG.comp hU) hG) v
    intro v hv
    obtain ⟨r,h₁,h₂⟩ := ((hr v hv).and (hr _ (hg v hv))).exists
    rw [←h₁,←h₂,he]
  constructor
  · intro y x; apply h (fun v => (v.1+Fourier.period,v.2)) (by fun_prop) _ (fun r v => (normalForcing_periodic ht f A B r w).1 v.2 v.1) (x,y)
    intro v hv; apply generic_translate hv; change Real.sin (_-(_+2*Real.pi)) = _
    rw [←sub_sub,Real.sin_sub_two_pi]
  · intro x y; apply h (fun v => (v.1,v.2+Fourier.period)) (by fun_prop) _ (fun r v => (normalForcing_periodic ht f A B r w).2 v.1 v.2) (x,y)
    intro v hv; apply generic_translate hv; change Real.sin ((_+2*Real.pi)-_) = _
    rw [show v.2+2*Real.pi-v.1=(v.2-v.1)+2*Real.pi by ring,Real.sin_add_two_pi]

theorem representative_mean_zero {t : ℝ} {ht : 0<t} {f : Petersen.Total → CorrectionValues} (hf : EquivariantCorrections f)
    {A B : ℝ} {w : Angle} {G : Angle → ℝ} (hG : Continuous G) (hr : RepresentsNormal ht f A B w G) :
    Fourier.angularMean G = 0 := by
  have h := Coefficients.torus_mean_zero_of_half_turn (f := fun y x => G (x,y))
    (representative_periodic hG hr).1 (fun y x => representative_half_turn hf hG hr (x,y))
  unfold Coefficients.angularMean at h
  simp only [intervalIntegral.integral_div] at h
  unfold Fourier.angularMean Fourier.period
  have hπ : 2*Real.pi ≠ 0 := by positivity
  field_simp [hπ] at h ⊢
  exact h

/-- The two mixed forcings have globally smooth, normally constant corrections
on the sphere product at every certified Fourier parameter. -/
theorem normal_correction (N : ℕ) (hN : 0<N) {f : Petersen.Total → CorrectionValues} (hf : EquivariantCorrections f)
    {A B : ℝ} {w : Angle} {G : Angle → ℝ} (hG : ContDiff ℝ ∞ G)
    (hr : RepresentsNormal (t:=Fourier.parameter N) (by unfold Fourier.parameter; positivity) f A B w G) :
    ∃ (g : Torus → ℝ) (H : Petersen.Total → ℝ), ContMDiff torusModel 𝓘(ℝ) ∞ g ∧
      Fourier.angularMean (g ∘ angles) = 0 ∧ Fourier.realCorrection (Fourier.parameter N) (g ∘ angles) = -G ∧
      ContMDiff totalModel 𝓘(ℝ) ∞ H ∧
      (∀ z : Torus, H (meridian z.1 0,meridian z.2 0) = g z) ∧
      ∀ z : Torus, fderiv ℝ (fun p : Angle => H (meridian z.1 p.1,meridian z.2 p.2)) 0 = 0 := by
  have hp := representative_periodic hG.continuous hr
  have hm := representative_mean_zero hf hG.continuous hr
  obtain ⟨F,⟨hs,hx,hy,h₀,he⟩,_⟩ := Fourier.existsUnique_real_solution N hN hG.neg
    (fun y x => congrArg Neg.neg (hp.1 y x)) (fun x y => congrArg Neg.neg (hp.2 x y))
    (by simpa [Fourier.angularMean,neg_mul,mul_neg] using congrArg Neg.neg hm)
  obtain ⟨g,⟨hg,hl⟩,_⟩ := existsUnique_descent hs hx hy
  exact ⟨g,extend g,hg,hl ▸ h₀,hl ▸ he,extend_smooth hg,restrict_extend g,normal_derivative_extend g⟩

end Petersen.MixedHalfTurn
