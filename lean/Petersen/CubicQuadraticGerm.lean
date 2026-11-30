import Petersen.CubicReducedVariation

/-! # The full quadratic sign condition survives the cubic correction -/

noncomputable section
namespace Petersen.MetricFamily
open Background BackgroundCurvature Background.LatitudeSlice CompactPlanes Perturbation Filter Topology
open scoped ContDiff

/-- Changing only the cubic scalar preserves the actual reduced quadratic
coefficient on every nearby valid flag in any one of the positivity charts. -/
theorem cubic_quadratic_near {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) {g₁ g₀ : ℝ → TotalMetric}
    (h₁ : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g₁ q).inner p X Y=assembled ht (amplitudes v) f q p X Y)
    (h₀ : ∀ᶠ q in 𝓝 0, ∀ p X Y, (g₀ q).inner p X Y=assembled ht (amplitudes v) (withChi f (fun _ => 0)) q p X Y)
    (S : Orthogonal) {c s : ℝ} (h : c^2+s^2=1)
    (M₁ : SectionalMinimum ht g₁ S c s) (M₀ : SectionalMinimum ht g₀ S c s) :
    ∀ᶠ k in 𝓝 (centralFlag c s), k∈validFlags → partialTime 2 M₁.value (0,k)=partialTime 2 M₀.value (0,k) := by
  obtain ⟨g,_,_,hr,hbg,_,he⟩ := cubic_correction_family ht v hf
  obtain ⟨M⟩ := timedMinimum_exists (t:=fun _ : ℝ × ℝ => t) (fun _ => ht) contDiff_const hr hbg S h
  let p₁ (q : ℝ) := (q,q^3)
  let p₀ (q : ℝ) := (q,(0:ℝ))
  have hrec := M.recenter_phase.self_of_nhds h hbg
  obtain ⟨N₁,e₁⟩ := hrec p₁ (contDiffAt_id.prodMk (contDiffAt_id.pow 3))
    (by simp [p₁]) (Eventually.of_forall fun _ => rfl)
  obtain ⟨N₀,e₀⟩ := hrec p₀ (contDiffAt_id.prodMk contDiffAt_const) rfl (Eventually.of_forall fun _ => rfl)
  have hm₁ := M₁.jet_germ N₁ (by
    filter_upwards [h₁,he] with q hq he p X Y using (hq p X Y).trans (he p X Y).1.symm)
  have hm₀ := M₀.jet_germ N₀ (by
    filter_upwards [h₀,he] with q hq he p X Y using (hq p X Y).trans (he p X Y).2.symm)
  filter_upwards [hm₁,hm₀] with k hk₁ hk₀ hv
  let m (u : ℝ × ℝ) := M.value (u,k)
  have hsm : ContDiff ℝ ∞ m := M.value_smooth.comp (contDiff_id.prodMk contDiff_const)
  change iteratedDeriv 2 (fun q => M₁.value (q,k)) 0=iteratedDeriv 2 (fun q => M₀.value (q,k)) 0
  rw [(hk₁ hv).iteratedDeriv_eq 2,(hk₀ hv).iteratedDeriv_eq 2]
  simp_rw [e₁,e₀]
  exact (cubic_path_jet (hsm.contDiffAt.of_le (by decide))).2.1

end Petersen.MetricFamily
