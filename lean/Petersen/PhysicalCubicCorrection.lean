import Petersen.TorusCubicPolarization
import Petersen.CubicEquatorEqualization

/-! # The actual equatorial cubic takes its torus mean after correction -/

noncomputable section
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily Perturbation DiagonalAxes AngularChart
open TorusExtension Filter Topology HorizontalAxis AngularVariation Manifold
open Real (cos sin)
open scoped ContDiff Matrix

private theorem unit_phase {a b : ℝ} (h : a^2+b^2=1) : ∃ θ,cos θ=a ∧ sin θ=b := by
  obtain ⟨δ,hc,hs⟩ := phase_of_unit a b h
  exact ⟨-δ,by rwa [Real.cos_neg],by rwa [Real.sin_neg]⟩

/-- A frame with north-pointing axis has physical longitudes even when
the two sphere points agree or are antipodal. -/
theorem north_frame_longitudes (F : Background.LatitudeSlice.Axes) (hb : F.b=ez) {c s : ℝ} (h : c^2+s^2=1) :
    ∃ x : Angle, F=longitudeAxes x.1 ∧ c=cos (x.2-x.1) ∧ s=sin (x.2-x.1) ∧
      move F.linear (Certificate.CheegerCurvature.center c s)=Cheeger.ambientPoint (equatorPoint x) := by
  have hz : F.p 2=0 := by have hh:=F.perp; rw [hb] at hh; simpa [ez,dotProduct,Fin.sum_univ_three] using hh
  have hunit : (F.p 0)^2+(F.p 1)^2=1 := by simpa [lengthSq,dotProduct,Fin.sum_univ_three,sq,hz] using F.p_unit
  obtain ⟨θ,hc,hs⟩ := unit_phase hunit
  obtain ⟨δ,hC,hS⟩ := unit_phase h
  have hp : F.p=![cos θ,sin θ,0] := by ext i; fin_cases i <;> simp [hc,hs,hz,Matrix.cons_val_two]
  have hF : F=longitudeAxes θ := by
    cases F with
    | mk p b _ _ _ =>
      change p=![cos θ,sin θ,0] at hp
      change b=ez at hb
      subst p; subst b; rfl
  refine ⟨(θ,θ+δ),hF,by simpa only [add_sub_cancel_left] using hC.symm,by simpa only [add_sub_cancel_left] using hS.symm,?_⟩
  rw [equatorPoint_ambient,hF,←hC,←hS]
  change ((longitudeAxes θ).linear ![1,0,0],(longitudeAxes θ).linear ![cos δ,sin δ,0])=_
  rw [←(longitudeAxes θ).ambient_rotation,←(longitudeAxes θ).ambient_rotation,rotate_apply,rotate_apply]
  simp [Real.cos_add,Real.sin_add]

/-- At the chosen quadratic irrational time, one smooth spatial scalar sets
the actual reduced cubic equal to its mean in every north-axis chart. -/
theorem equatorial_cubic_is_mean (N : ℕ) (hN : 0<N) (ht : 0<Fourier.parameter N)
    (v : AmplitudeSpace) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (hχ₀ : ∀ p,(f p).chi=0) :
    ∃ χ : Petersen.Total → ℝ, ContMDiff totalModel 𝓘(ℝ) ∞ χ ∧
      ∀ (g : ℝ → TotalMetric), (∀ᶠ q in 𝓝 0, ∀ p X Y, (g q).inner p X Y=assembled ht (amplitudes v) (withChi f χ) q p X Y) →
      ∀ (F : Background.LatitudeSlice.Axes), F.b=ez → ∀ (c s : ℝ) (h : c^2+s^2=1) (M : SectionalMinimum ht g F.rotation c s),
        partialTime 3 M.value (0,centralFlag c s)/6=(1+2*Fourier.parameter N)*Fourier.angularMean (torusCubic ht v hf) := by
  let V := torusCubic ht v hf
  obtain ⟨χ,hχ,he⟩ := equalize_equatorial_cubic N hN V (torusCubic_smooth ht v hf hχ₀)
    (torusCubic_periodic ht v hf).1 (torusCubic_periodic ht v hf).2
  obtain ⟨g₀,_,_,h₀,hbg,hr⟩ := smooth_deformation ht (amplitudes v) hf
  have hf₀ : withChi f (fun _ => 0)=f := by
    funext p; unfold withChi; cases H : f p; simpa [H] using hχ₀ p |>.symm
  refine ⟨χ,hχ,fun g hg F hb c s h M => ?_⟩
  obtain ⟨x,hF,hc,hs,hP⟩ := north_frame_longitudes F hb h
  let M₀ := sectionalMinimum ht hr hbg F.rotation h
  have hcor := he ht v f hf g g₀ hg (hf₀.symm ▸ h₀) F c s h M M₀ x 1 (Or.inl rfl)
    (by simpa only [one_smul] using (F.linear_b.trans hb)) hP
  apply (fun h => (hcor h).2)
  have hjet : torusJet ht v hf 3 x=partialTime 3 M₀.value (0,centralFlag c s) := by
    subst F; subst c; subst s; exact flagJet_eq ht v hf _ _ h₀ _ _
  change _=(1+2*Fourier.parameter N)*(torusJet ht v hf 3 x/(6*(1+2*Fourier.parameter N)))
  rw [hjet]
  field_simp [show 1+2*Fourier.parameter N≠0 by positivity]

end Petersen.CompactPlanes
