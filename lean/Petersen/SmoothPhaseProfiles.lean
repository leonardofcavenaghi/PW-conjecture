import Petersen.PhysicalPhaseProfiles
import Petersen.PhaseExtension
import Petersen.TimedPhaseProfile

/-! # Jointly smooth extensions of all three Section 5 profiles in time and relative angle -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart AngularVariation Filter Topology
open GaugeComparison Certificate.BackgroundJets Coefficients BackgroundCurvature CompactPlanes FixedLatitude Function
open Real (sin cos exp)
open scoped Matrix ContDiff Manifold

def phaseSum (A B : ℝ) (z : ℝ×ℝ) :=
  let ht:=Real.exp_pos z.1
  A^2*phaseQuadratic ht 1 0 1 z.2+B^2*phaseQuadratic ht 0 1 1 z.2+2*A*B*mixedPhase ht 1 z.2

/-- One global smooth function of logtime and phase agrees on generic
phases with the actual profile in any chosen pair of amplitudes. -/
theorem smooth_phase_sum (A B : ℝ) :
    ∃ F : ℝ×ℝ → ℝ,ContDiff ℝ ∞ F ∧ ∀ z,sin z.2≠0 → F z=phaseSum A B z := by
  apply smooth_phase_extension
  intro u
  let t₀:=exp u.1
  have ht₀ : 0<t₀ := Real.exp_pos _
  have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  let v : AmplitudeSpace := ![5/3*A,5/4*B,0,0]
  obtain ⟨H,hH,he⟩:=smooth_timed_phase_profile ht₀ hf (fun _=>rfl) profileFrame.rotation u.2 v
  let L (z : ℝ×ℝ):=(z.1-u.1,z.2)
  have hL : ContDiff ℝ ∞ L := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have ht (z : ℝ×ℝ) : t₀*exp (L z).1=exp z.1 := by simp only [L,t₀,Real.exp_sub]; field_simp
  let F (z : ℝ×ℝ):=1/(1+2*exp z.1)*(H 2 (L z))/2
  have hd : ∀ z : ℝ×ℝ,1+2*exp z.1≠0 := fun z=>by positivity
  have hF : ContDiff ℝ ∞ F := by
    apply ContDiff.div_const
    refine (contDiff_const.div (contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst))) hd).mul ((hH 2).comp hL)
  refine ⟨F,hF.contDiffAt,?_⟩
  have hto : Tendsto L (𝓝 u) (𝓝 (0,u.2)) := by simpa only [L,sub_self] using hL.continuous.tendsto u
  filter_upwards [hto.eventually he] with z hz hn
  obtain ⟨g,M,hg,hreal,hjet⟩:=hz
  have hphys:=physical_moving_profile (t:=t₀*exp (L z).1) (mul_pos ht₀ (Real.exp_pos _)) A B hg hreal (L z).2 hn M
  rw [hjet 2] at hphys
  dsimp only [F,phaseSum,L] at hphys ⊢
  simpa only [show t₀*exp (z.1-u.1)=exp z.1 from ht z] using hphys

structure SmoothPhaseProfiles where
  aa : ℝ×ℝ → ℝ
  bb : ℝ×ℝ → ℝ
  ab : ℝ×ℝ → ℝ
  aa_smooth : ContDiff ℝ ∞ aa
  bb_smooth : ContDiff ℝ ∞ bb
  ab_smooth : ContDiff ℝ ∞ ab
  aa_generic : ∀ x δ,sin δ≠0 → aa (x,δ)=phaseQuadratic (Real.exp_pos x) 1 0 1 δ
  bb_generic : ∀ x δ,sin δ≠0 → bb (x,δ)=phaseQuadratic (Real.exp_pos x) 0 1 1 δ
  ab_generic : ∀ x δ,sin δ≠0 → ab (x,δ)=mixedPhase (Real.exp_pos x) 1 δ

/-- In particular smooth extension through the diagonal and antidiagonal
follows from the actual sectional minimum, including for the mixed profile. -/
theorem smooth_profiles_exist : Nonempty SmoothPhaseProfiles := by
  obtain ⟨aa,haa,hea⟩:=smooth_phase_sum 1 0
  obtain ⟨bb,hbb,heb⟩:=smooth_phase_sum 0 1
  obtain ⟨pp,hp,hep⟩:=smooth_phase_sum 1 1
  obtain ⟨mm,hm,hem⟩:=smooth_phase_sum (-1) 1
  refine ⟨⟨aa,bb,fun z=>(pp z-mm z)/4,haa,hbb,(hp.sub hm).div_const _,?_,?_,?_⟩⟩
  · intro x δ h; simpa [phaseSum] using hea (x,δ) h
  · intro x δ h; simpa [phaseSum] using heb (x,δ) h
  · intro x δ h
    refine (congrArg₂ (fun a b : ℝ=>(a-b)/4) (hep (x,δ) h) (hem (x,δ) h)).trans ?_
    have pol (a b c : ℝ) :
        ((1:ℝ)^2*a+1^2*b+2*1*1*c-((-1:ℝ)^2*a+1^2*b+2*(-1)*1*c))/4=c := by ring
    exact pol _ _ _

end Petersen.DiagonalAxes
