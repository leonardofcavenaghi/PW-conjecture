import Petersen.AngularGraphMinimum
import Petersen.AngularCorrectionDifference
import Petersen.DiagonalAxisMeans

/-! # The actual reduced curvature for the corrected A,B metric -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart AngularVariation FlatCoordinates Filter Topology Metric
open GaugeComparison Certificate.BackgroundJets Coefficients
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total

/-- Any two smooth global scalar corrections change the actual minimized
curvature, on any common plane ball, by the corresponding Fourier operator. -/
theorem corrected_minimum_difference {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (hgen : (P.1 ⬝ᵥ P.2)^2<1) {A B : ℝ} {f g : Petersen.Total → CorrectionValues} {G H : Family}
    (hG : ChartRealizes hp ht ⟨A,B,0,0⟩ f G) (hH : ChartRealizes hp ht ⟨A,B,0,0⟩ g H)
    (hf : SmoothCorrections f) (hg : SmoothCorrections g) (hsmG : ContDiff ℝ ∞ G) (hsmH : ContDiff ℝ ∞ H)
    {r : ℝ} (hr : 0<r) :
    iteratedDeriv 2 (longitudeMinimum G r) 0/2-iteratedDeriv 2 (longitudeMinimum H r) 0/2=
      Fourier.realCorrection t (diagonalScalar hp A B f g) 0 := by
  have hf₁ : slice (timeD G) 0=slice (timeD H) 0 := by
    funext x U V
    exact sub_eq_zero.mp (hG.first_difference hH hf hg hsmG hsmH x U V)
  have hi:=longitude_minimum_compare hp ht hgen hsmG hsmH hG.background hH.background hf₁ hr
  have hpr:=angular_principal hsmG hsmH 0 angleInclude 0
  simp only [map_zero,add_zero] at hpr
  exact hi.trans (hpr.symm.trans (diagonal_principal hG hH hf hg hsmG hsmH))

theorem original_minimum {P : T} {b : Vec} {hp : Equatorial P b} {t : ℝ} {ht : 0<t}
    {A B : ℝ} {G : Family} (hG : ChartRealizes hp ht ⟨A,B,0,0⟩ uncorrected G) (r : ℝ) :
    longitudeMinimum G r =ᶠ[𝓝 0] minimum P b ht (A • ex,B • ey) r := by
  have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  filter_upwards [hG,eventually_vert_positive ht (⟨A,B,0,0⟩:Amplitudes) hf] with q hq hpos
  have he : slice G q=tensor (field P b ht (A • ex,B • ey) q) := by
    funext x U V
    exact (hq x U V).trans (field_original hp ht A B q hpos x U V).symm
  have hg : (fun v=>longitudeGraph G (q,v))=graph P b ht (A • ex,B • ey) q := by
    funext v
    rw [longitudeGraph_apply,he]
    rfl
  rw [longitudeMinimum,minimum,hg]

/-- The universal three phase functions and the linear angular correction
together compute the second derivative of the corrected metric's minimum. -/
theorem corrected_quadratic {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (hgen : (P.1 ⬝ᵥ P.2)^2<1) {A B : ℝ} {f : Petersen.Total → CorrectionValues} {G : Family}
    (hG : ChartRealizes hp ht ⟨A,B,0,0⟩ f G) (hf : SmoothCorrections f) (hsmG : ContDiff ℝ ∞ G) :
    ∃ δ : ℝ,Real.cos δ=P.1 ⬝ᵥ P.2 ∧
      iteratedDeriv 2 (longitudeMinimum G 1) 0/2=
      (b ⬝ᵥ (A • ex))^2*phaseQuadratic ht 1 0 1 δ+(b ⬝ᵥ (B • ey))^2*phaseQuadratic ht 0 1 1 δ+
      2*(b ⬝ᵥ (A • ex))*(b ⬝ᵥ (B • ey))*mixedPhase ht 1 δ+
      Fourier.realCorrection t (diagonalScalar hp A B f uncorrected) 0 := by
  have hz : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  obtain ⟨H,hH,hIH⟩:=exists_angular_realization hp ht ⟨A,B,0,0⟩ hz
  have hgap:=corrected_minimum_difference hp ht hgen hG hIH hf hz hsmG hH (r:=1) zero_lt_one
  rw [(original_minimum hIH 1).iteratedDeriv_eq 2] at hgap
  obtain ⟨δ,hδ,hQ⟩:=relative_quadratic hp ht hgen
  change iteratedDeriv 2 (longitudeMinimum G 1) 0/2-secondMinimum P b ht (A • ex,B • ey) 1=_ at hgap
  rw [hQ] at hgap
  exact ⟨δ,hδ,(sub_eq_iff_eq_add.mp hgap).trans (add_comm _ _)⟩

end Petersen.DiagonalAxes
