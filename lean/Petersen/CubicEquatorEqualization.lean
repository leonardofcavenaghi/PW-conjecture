import Petersen.EquatorialCorrection
import Petersen.EquatorialMean

/-! # Making the actual reduced cubic constant on the distinguished torus -/

noncomputable section
namespace Petersen.MetricFamily
open Manifold Background BackgroundCurvature Background.LatitudeSlice CompactPlanes DiagonalAxes AngularChart
open Filter Topology Perturbation TorusExtension AngularVariation MeasureTheory
open scoped ContDiff Matrix Interval

private theorem centered_mean {V : Angle → ℝ} (hc : Continuous V) :
    Fourier.angularMean (fun x => Fourier.angularMean V-V x)=0 := by
  let T := Fourier.period
  let m := Fourier.angularMean V
  have hi (y : ℝ) : IntervalIntegrable (fun x => V (x,y)) volume 0 T :=
    (hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have he (y : ℝ) : (∫ x in (0:ℝ)..T, (m-V (x,y)))=T*m-∫ x in (0:ℝ)..T, V (x,y) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hi y),intervalIntegral.integral_const]
    simp
  have hs : Continuous (fun y => ∫ x in (0:ℝ)..T, V (x,y)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hc.comp (continuous_snd.prodMk continuous_fst)
  change T⁻¹^2*(∫ y in (0:ℝ)..T, ∫ x in (0:ℝ)..T, (m-V (x,y)))=0
  simp_rw [he]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hs.intervalIntegrable _ _),intervalIntegral.integral_const]
  dsimp only [m,Fourier.angularMean]
  have hT : T≠0 := by dsimp [T,Fourier.period]; positivity
  change T⁻¹^2*((T-0)*(T*(T⁻¹^2*_))-_)=0
  field_simp [hT]
  ring

/-- For any smooth periodic profile V, the Fourier equation supplies one
global smooth scalar χ. At every equatorial flag whose uncorrected cubic
is V in the angular frame, the corrected intrinsic sectional coefficient
equals (1+2t) times the physical mean of V. Both choices of oriented axis
and both exceptional phases are covered. -/
theorem equalize_equatorial_cubic (N : ℕ) (hN : 0<N) (V : Angle → ℝ)
    (hV : ContDiff ℝ ∞ V) (hx : ∀ y, Function.Periodic (fun x => V (x,y)) Fourier.period)
    (hy : ∀ x, Function.Periodic (fun y => V (x,y)) Fourier.period) :
    ∃ χ : Petersen.Total → ℝ, ContMDiff totalModel 𝓘(ℝ) ∞ χ ∧
      ∀ (ht : 0<Fourier.parameter N) (v : AmplitudeSpace) (f : Petersen.Total → CorrectionValues),
        SmoothCorrections f → ∀ (g₁ g₀ : ℝ → TotalMetric),
        (∀ᶠ q in 𝓝 0, ∀ p X Y, (g₁ q).inner p X Y=assembled ht (amplitudes v) (withChi f χ) q p X Y) →
        (∀ᶠ q in 𝓝 0, ∀ p X Y, (g₀ q).inner p X Y=assembled ht (amplitudes v) (withChi f (fun _ => 0)) q p X Y) →
        ∀ (F : Background.LatitudeSlice.Axes) (c s : ℝ) (h : c^2+s^2=1)
          (M₁ : SectionalMinimum ht g₁ F.rotation c s) (M₀ : SectionalMinimum ht g₀ F.rotation c s)
          (x : Angle) (ε : ℝ), (ε=1 ∨ ε= -1) → F.linear ez=ε • ez →
          move F.linear (Certificate.CheegerCurvature.center c s)=Cheeger.ambientPoint (equatorPoint x) →
          let k := centralFlag c s
          partialTime 3 M₀.value (0,k)/6=(1+2*Fourier.parameter N)*V x →
          partialTime 2 M₁.value (0,k)=partialTime 2 M₀.value (0,k) ∧
          partialTime 3 M₁.value (0,k)/6=(1+2*Fourier.parameter N)*Fourier.angularMean V := by
  let m := Fourier.angularMean V
  obtain ⟨u,⟨hu,hux,huy,_,he⟩,_⟩ := Fourier.existsUnique_real_solution N hN
    (g:=fun x => m-V x) (contDiff_const.sub hV) (fun y x => congrArg (m-·) (hx y x)) (fun x y => congrArg (m-·) (hy x y))
    (centered_mean hV.continuous)
  obtain ⟨G,⟨hG,hGu⟩,_⟩ := existsUnique_descent hu hux huy
  let χ := extend G
  have hχ : ContMDiff totalModel 𝓘(ℝ) ∞ χ := extend_smooth hG
  refine ⟨χ,hχ,?_⟩
  intro ht v f hf g₁ g₀ h₁ h₀ F c s h M₁ M₀ x ε hε haxis hP k hraw
  let hb := rotated_equatorial F (center_equatorial h)
  have hfield : chiAngles hb (withChi f χ)=fun q => u (x+ε • q) := by
    funext q
    change χ (sphereParam hb (angleInclude q))=_
    rw [chart_equator hb x hP hε haxis]
    exact (restrict_extend G (angles _)).trans (congrFun hGu _)
  have hcor := congrFun he x
  have hjet := cubic_reduced_variation ht v (smooth_withChi hf hχ) h₁ h₀ F h M₁ M₀
  obtain ⟨h₂,h₃⟩ := hjet
  change _=(1+2*Fourier.parameter N)*(ez ⬝ᵥ F.linear ez)^2*Fourier.realCorrection _ (chiAngles hb _) 0 at h₃
  rw [hfield,correction_equator_chart _ _ (hu.of_le (by decide)) _ hε,hcor] at h₃
  have haxis' : (ez ⬝ᵥ F.linear ez)^2=1 := by
    rw [haxis]; rcases hε with rfl | rfl <;> norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  rw [haxis',mul_one] at h₃
  refine ⟨h₂,?_⟩
  dsimp only [k] at hraw ⊢
  dsimp only [m] at h₃
  linarith only [h₃,hraw]

end Petersen.MetricFamily
