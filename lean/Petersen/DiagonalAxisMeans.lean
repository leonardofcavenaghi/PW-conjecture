import Petersen.DiagonalAxisCertificate
import Petersen.RelativeCorrection

/-! # Angular means and relative-angle corrections of the actual diagonal phase profiles -/

noncomputable section
namespace Petersen.DiagonalAxes
open Real MeasureTheory Coefficients Antipodal Certificate.BackgroundJets Background Perturbation Matrix Manifold
open scoped ContDiff Matrix

def diagonalMean : DiagonalAxis → ℝ
  | .A => meanAA
  | .B => meanBB

theorem profile_properties (a : DiagonalAxis) :
    let F := fun x : ℝ=>diagonalPhase a (sin x^2)
    ContDiff ℝ ∞ F ∧ Function.Periodic F (2*π) ∧ (∀ x,F (-x)=F x) ∧ angularMean F=diagonalMean a := by
  dsimp only
  refine ⟨?_,fun x=>by simp only [sin_add_two_pi],fun x=>by simp only [sin_neg,neg_sq],?_⟩
  · cases a <;> simp only [diagonalPhase,faa,fbb] <;> fun_prop (disch := intro x; positivity)
  · cases a
    · exact angularMean_faa
    · exact angularMean_fbb

/-- Both positive diagonal coefficients and the vanishing mixed mean
are angular averages of the actual Schur-assembled graph infima. -/
theorem phase_means :
    angularMean (phaseQuadratic (t:=1) zero_lt_one 1 0 1)=meanAA ∧
    angularMean (phaseQuadratic (t:=1) zero_lt_one 0 1 1)=meanBB ∧
    angularMean (mixedPhase (t:=1) zero_lt_one 1)=0 ∧ 0<meanAA ∧ 0<meanBB := by
  have ha : ∀ᵐ δ : ℝ,sin δ≠0 := by
    filter_upwards [(Set.countable_range (fun n : ℤ=>(n:ℝ)*π)).ae_notMem volume] with δ hd
    exact fun hx=>hd (Real.sin_eq_zero_iff.mp hx)
  have he (a : DiagonalAxis) :
      angularMean (phaseQuadratic (t:=1) zero_lt_one a.amplitudes.A a.amplitudes.B 1)=diagonalMean a := by
    rw [←(profile_properties a).2.2.2]
    unfold angularMean
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ha] with δ hs _ using phase_second_certificate a δ hs
  exact ⟨he .A,he .B,mixedPhase_mean_zero _ _,meanAA_pos,meanBB_pos⟩

/-- Each diagonal generic phase profile has a global smooth scalar
correction on the manifold giving the positive constant mean. -/
theorem diagonal_corrections (a : DiagonalAxis) :
    ∃ (f : ℝ → ℝ) (g : Total → ℝ), angularMean f=0 ∧ ContMDiff totalModel 𝓘(ℝ) ∞ g ∧
      (∀ (p : Total) (δ : ℝ),RelativeExtension.relativeCos p=cos δ → g p=f δ) ∧
      (∀ p : ℝ×ℝ,sin (p.2-p.1)≠0 →
        phaseQuadratic (t:=1) zero_lt_one a.amplitudes.A a.amplitudes.B 1 (p.2-p.1)+
        Fourier.realCorrection 1 (fun x=>f (x.2-x.1)) p=diagonalMean a) ∧ 0<diagonalMean a := by
  obtain ⟨hs,hper,he,hm⟩:=profile_properties a
  obtain ⟨f,g,hf,hg,hfg,heq⟩:=RelativeCorrection.global_correction (t:=1) zero_lt_one hs hper he
  refine ⟨f,g,hf,hg,hfg,fun p h=>?_,?_⟩
  · rw [phase_second_certificate a _ h,←hm]
    exact heq p
  · cases a
    · exact meanAA_pos
    · exact meanBB_pos

/-- Equation (5.5) at parameter one, including the explicit rational
diagonal profiles and the genuine mixed profile. -/
theorem relative_at_one {p : Background.Total} {b : Vec} (hp : Equatorial p b) (hgen : (p.1 ⬝ᵥ p.2)^2<1) :
    ∃ δ : ℝ,cos δ=p.1 ⬝ᵥ p.2 ∧ ∀ W : Axes,
      let x:=b ⬝ᵥ W.1
      let y:=b ⬝ᵥ W.2
      secondMinimum p b (t:=1) zero_lt_one W 1=x^2*faa (sin δ^2)+y^2*fbb (sin δ^2)+
        2*x*y*mixedPhase (t:=1) zero_lt_one 1 δ := by
  obtain ⟨δ,hδ,hQ⟩:=relative_quadratic hp (t:=1) zero_lt_one hgen
  have hs : sin δ≠0 := by
    intro h
    have hh:=cos_sq_add_sin_sq δ
    rw [hδ,h] at hh
    linarith
  have hA : phaseQuadratic (t:=1) zero_lt_one 1 0 1 δ=faa (sin δ^2) := phase_second_certificate .A δ hs
  have hB : phaseQuadratic (t:=1) zero_lt_one 0 1 1 δ=fbb (sin δ^2) := phase_second_certificate .B δ hs
  exact ⟨δ,hδ,fun W=>by simpa only [hA,hB] using hQ W⟩

end Petersen.DiagonalAxes
