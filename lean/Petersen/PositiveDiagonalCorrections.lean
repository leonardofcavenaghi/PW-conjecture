import Petersen.RelativeAngularMinimum

/-! # The constant positive diagonal terms of the actual corrected curvature -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart AngularVariation Filter Topology Metric
open GaugeComparison Certificate.BackgroundJets Coefficients MeasureTheory
open Real (sin cos)
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total

private theorem relative_solution {t : ℝ} (ht : 0<t) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : Function.Periodic F (2*Real.pi)) (he : ∀ x,F (-x)=F x) :
    ∃ f : RelativeFunction, angularMean f.toFun=0 ∧ ∀ δ,F δ+ (-(2*(1+2*t)^2)⁻¹)*iteratedDeriv 2 f.toFun δ=angularMean F := by
  obtain ⟨f,⟨hs,hp,hE,hm,hODE⟩,_⟩:=RelativeCorrection.existsUnique_even_correction ht hF hper he
  exact ⟨⟨f,hs,hp,hE⟩,hm,fun δ=>by rw [show (⟨f,hs,hp,hE⟩:RelativeFunction).toFun=f from rfl,hODE]; ring⟩

private theorem exact_diagonal_solution (a : DiagonalAxis) :
    ∃ f : RelativeFunction,angularMean f.toFun=0 ∧ ∀ δ,sin δ≠0 →
      phaseQuadratic (t:=1) zero_lt_one a.amplitudes.A a.amplitudes.B 1 δ+
        (-(2*(1+2*(1:ℝ))^2)⁻¹)*iteratedDeriv 2 f.toFun δ=diagonalMean a := by
  obtain ⟨hs,hp,he,hm⟩:=profile_properties a
  obtain ⟨f,hf,hsol⟩:=relative_solution (t:=1) zero_lt_one hs hp he
  exact ⟨f,hf,fun δ h=>by rw [phase_second_certificate a δ h,←hm]; exact hsol δ⟩

/-- One globally smooth correction tensor makes both actual diagonal
coefficients constant and positive, for all planes at once. With this
choice the only surviving phase dependence is the mixed cross term. -/
theorem constant_diagonal_coefficients :
    ∃ aa bb : RelativeFunction,angularMean aa.toFun=0 ∧ angularMean bb.toFun=0 ∧
      SmoothCorrections (correctionValues aa bb RelativeFunction.zero) ∧
      ∀ {P : T} {b : Vec} (hp : Equatorial P b), (P.1 ⬝ᵥ P.2)^2<1 → ∀ (A B : ℝ) {G : Family},
      ChartRealizes hp (t:=1) zero_lt_one ⟨A,B,0,0⟩ (correctionValues aa bb RelativeFunction.zero) G → ContDiff ℝ ∞ G →
      ∃ δ : ℝ,cos δ=P.1 ⬝ᵥ P.2 ∧
        iteratedDeriv 2 (longitudeMinimum G 1) 0/2=
          (A*(ex ⬝ᵥ b))^2*meanAA+(B*(ey ⬝ᵥ b))^2*meanBB+
          2*(A*(ex ⬝ᵥ b))*(B*(ey ⬝ᵥ b))*mixedPhase (t:=1) zero_lt_one 1 δ := by
  obtain ⟨aa,haa,ha⟩:=exact_diagonal_solution .A
  obtain ⟨bb,hbb,hb⟩:=exact_diagonal_solution .B
  refine ⟨aa,bb,haa,hbb,correctionValues_smooth ..,?_⟩
  intro P b hp hgen A B G hG hsm
  obtain ⟨δ,hδ,hs,hval⟩:=corrected_relative_values hp (t:=1) zero_lt_one hgen aa bb RelativeFunction.zero A B hG hsm
  have h₁ : phaseQuadratic (t:=1) zero_lt_one 1 0 1 δ+_ = meanAA := ha δ hs
  have h₂ : phaseQuadratic (t:=1) zero_lt_one 0 1 1 δ+_ = meanBB := hb δ hs
  exact ⟨δ,hδ,by simpa only [h₁,h₂,RelativeFunction.zero,iteratedDeriv_const,if_neg (by decide : 2≠0),mul_zero,add_zero] using hval⟩

private theorem mean_of_generic_match {F : ℝ → ℝ} {t : ℝ} (ht : 0<t) (he : ∀ δ,sin δ≠0 → F δ=mixedPhase ht 1 δ) :
    angularMean F=0 := by
  rw [←mixedPhase_mean_zero ht 1]
  unfold angularMean
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(Set.countable_range (fun n : ℤ=>(n:ℝ)*Real.pi)).ae_notMem volume] with δ hδ _
  exact he δ (fun hx=>hδ (Real.sin_eq_zero_iff.mp hx))

/-- Equation (5.8) for the true corrected minimum. The only analytic
input here is a smooth even periodic extension of the mixed generic
phase profile across the two nongeneric phases. -/
theorem positive_corrected_coefficients {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hper : Function.Periodic F (2*Real.pi))
    (he : ∀ δ,F (-δ)=F δ) (hmatch : ∀ δ,sin δ≠0 → F δ=mixedPhase (t:=1) zero_lt_one 1 δ) :
    ∃ aa bb ab : RelativeFunction,
      angularMean aa.toFun=0 ∧ angularMean bb.toFun=0 ∧ angularMean ab.toFun=0 ∧
      SmoothCorrections (correctionValues aa bb ab) ∧
      ∀ {P : T} {b : Vec} (hp : Equatorial P b), (P.1 ⬝ᵥ P.2)^2<1 → ∀ (A B : ℝ) {G : Family},
      ChartRealizes hp (t:=1) zero_lt_one ⟨A,B,0,0⟩ (correctionValues aa bb ab) G → ContDiff ℝ ∞ G →
      iteratedDeriv 2 (longitudeMinimum G 1) 0/2=(A*(ex ⬝ᵥ b))^2*meanAA+(B*(ey ⬝ᵥ b))^2*meanBB := by
  obtain ⟨aa,haa,ha⟩:=exact_diagonal_solution .A
  obtain ⟨bb,hbb,hb⟩:=exact_diagonal_solution .B
  obtain ⟨ab,hab,hs⟩:=relative_solution (t:=1) zero_lt_one hF hper he
  have hzm:=mean_of_generic_match (t:=1) zero_lt_one hmatch
  refine ⟨aa,bb,ab,haa,hbb,hab,correctionValues_smooth ..,?_⟩
  intro P b hp hgen A B G hG hsm
  obtain ⟨δ,_,hn,hval⟩:=corrected_relative_values hp (t:=1) zero_lt_one hgen aa bb ab A B hG hsm
  have h₁ : phaseQuadratic (t:=1) zero_lt_one 1 0 1 δ+_ = meanAA := ha δ hn
  have h₂ : phaseQuadratic (t:=1) zero_lt_one 0 1 1 δ+_ = meanBB := hb δ hn
  have h₃:=hs δ
  rw [hzm,hmatch δ hn] at h₃
  simpa only [h₁,h₂,h₃,mul_zero,add_zero] using hval

/-- The construction uses the same operator at each positive Cheeger time.
All three smooth phase extensions may be supplied by the moving-plane
reduction. The mixed mean is forced to vanish by the antipodal symmetry. -/
theorem corrected_profile_means {t : ℝ} (ht : 0<t) (Faa Fbb Fab : RelativeFunction)
    (hAA : ∀ δ,sin δ≠0 → Faa.toFun δ=phaseQuadratic ht 1 0 1 δ)
    (hBB : ∀ δ,sin δ≠0 → Fbb.toFun δ=phaseQuadratic ht 0 1 1 δ)
    (hAB : ∀ δ,sin δ≠0 → Fab.toFun δ=mixedPhase ht 1 δ) :
    ∃ aa bb ab : RelativeFunction,
      angularMean aa.toFun=0 ∧ angularMean bb.toFun=0 ∧ angularMean ab.toFun=0 ∧
      SmoothCorrections (correctionValues aa bb ab) ∧
      ∀ {P : T} {b : Vec} (hp : Equatorial P b), (P.1 ⬝ᵥ P.2)^2<1 → ∀ (A B : ℝ) {G : Family},
      ChartRealizes hp ht ⟨A,B,0,0⟩ (correctionValues aa bb ab) G → ContDiff ℝ ∞ G →
      iteratedDeriv 2 (longitudeMinimum G 1) 0/2=
        (A*(ex ⬝ᵥ b))^2*angularMean Faa.toFun+(B*(ey ⬝ᵥ b))^2*angularMean Fbb.toFun := by
  obtain ⟨aa,haa,ha⟩:=relative_solution ht Faa.smooth Faa.periodic Faa.even
  obtain ⟨bb,hbb,hb⟩:=relative_solution ht Fbb.smooth Fbb.periodic Fbb.even
  obtain ⟨ab,hab,hs⟩:=relative_solution ht Fab.smooth Fab.periodic Fab.even
  refine ⟨aa,bb,ab,haa,hbb,hab,correctionValues_smooth ..,?_⟩
  intro P b hp hgen A B G hG hsm
  obtain ⟨δ,_,hn,hval⟩:=corrected_relative_values hp ht hgen aa bb ab A B hG hsm
  have h₁:=ha δ
  have h₂:=hb δ
  have h₃:=hs δ
  rw [hAA δ hn] at h₁
  rw [hBB δ hn] at h₂
  rw [mean_of_generic_match ht hAB,hAB δ hn] at h₃
  simpa only [h₁,h₂,h₃,mul_zero,add_zero] using hval

end Petersen.DiagonalAxes
