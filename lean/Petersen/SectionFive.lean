import Petersen.SmoothPhaseProfiles

/-! # The corrected quadratic curvature and persistence of its positive diagonal means -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal Filter Topology Coefficients MeasureTheory
open GaugeComparison Certificate.BackgroundJets
open Real (sin exp log)
open scoped Matrix ContDiff
local notation "T" => Background.Total

private def relativeProfile (F : ℝ×ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (x : ℝ) (u : ℝ → ℝ)
    (hm : ∀ θ,sin θ≠0 → F (x,θ)=u θ) (he : ∀ θ,u (-θ)=u θ) (hp : Function.Periodic u (2*Real.pi)) : RelativeFunction :=
  let hs : ContDiff ℝ ∞ (fun θ=>F (x,θ)):=hF.comp (contDiff_const.prodMk contDiff_id)
  let h:=extend_phase_symmetries hs.continuous hm he hp
  ⟨fun θ=>F (x,θ),hs,h.2,h.1⟩

private theorem matching_mean {F G : ℝ → ℝ} (he : ∀ θ,sin θ≠0 → F θ=G θ) : angularMean F=angularMean G := by
  unfold angularMean
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(Set.countable_range (fun n : ℤ=>(n:ℝ)*Real.pi)).ae_notMem volume] with δ hδ _
  exact he δ (fun hx=>hδ (Real.sin_eq_zero_iff.mp hx))

def SmoothPhaseProfiles.meanA (p : SmoothPhaseProfiles) (t : ℝ) := angularMean fun θ=>p.aa (log t,θ)
def SmoothPhaseProfiles.meanB (p : SmoothPhaseProfiles) (t : ℝ) := angularMean fun θ=>p.bb (log t,θ)

theorem SmoothPhaseProfiles.means_at_one (p : SmoothPhaseProfiles) : p.meanA 1=meanAA ∧ p.meanB 1=meanBB := by
  have hA : ∀ δ,sin δ≠0 → p.aa (0,δ)=phaseQuadratic (t:=1) zero_lt_one 1 0 1 δ := by
    simpa only [Real.exp_zero] using p.aa_generic 0
  have hB : ∀ δ,sin δ≠0 → p.bb (0,δ)=phaseQuadratic (t:=1) zero_lt_one 0 1 1 δ := by
    simpa only [Real.exp_zero] using p.bb_generic 0
  simpa only [meanA,meanB,Real.log_one] using
    And.intro ((matching_mean hA).trans phase_means.1) ((matching_mean hB).trans phase_means.2.1)

theorem SmoothPhaseProfiles.positive_near_one (p : SmoothPhaseProfiles) :
    ∀ᶠ t in 𝓝 (1:ℝ),0<p.meanA t ∧ 0<p.meanB t := by
  have ha : ContinuousAt p.meanA 1 := (angularMean_continuous p.aa_smooth.continuous).continuousAt.comp (Real.continuousAt_log one_ne_zero)
  have hb : ContinuousAt p.meanB 1 := (angularMean_continuous p.bb_smooth.continuous).continuousAt.comp (Real.continuousAt_log one_ne_zero)
  obtain ⟨ha₀,hb₀⟩:=p.means_at_one
  exact (continuousAt_const.eventually_lt ha (ha₀ ▸ meanAA_pos)).and (continuousAt_const.eventually_lt hb (hb₀ ▸ meanBB_pos))

/-- At each positive time a single globally smooth choice of the three
correction tensors makes the actual reduced quadratic coefficient
a diagonal form on every generic flag. -/
theorem SmoothPhaseProfiles.corrected_metric (p : SmoothPhaseProfiles) {t : ℝ} (ht : 0<t) :
    ∃ aa bb ab : RelativeFunction,angularMean aa.toFun=0 ∧ angularMean bb.toFun=0 ∧ angularMean ab.toFun=0 ∧
      SmoothCorrections (correctionValues aa bb ab) ∧
      ∀ {P : T} {b : Vec} (hp : Equatorial P b), (P.1 ⬝ᵥ P.2)^2<1 → ∀ (A B : ℝ) {G : Family},
      ChartRealizes hp ht ⟨A,B,0,0⟩ (correctionValues aa bb ab) G → ContDiff ℝ ∞ G →
      iteratedDeriv 2 (longitudeMinimum G 1) 0/2=(A*(ex ⬝ᵥ b))^2*p.meanA t+(B*(ey ⬝ᵥ b))^2*p.meanB t := by
  let x:=log t
  have hx : exp x=t := Real.exp_log ht
  have Haa : ∀ δ,sin δ≠0 → p.aa (x,δ)=phaseQuadratic ht 1 0 1 δ := by simpa only [hx] using p.aa_generic x
  have Hbb : ∀ δ,sin δ≠0 → p.bb (x,δ)=phaseQuadratic ht 0 1 1 δ := by simpa only [hx] using p.bb_generic x
  have Hab : ∀ δ,sin δ≠0 → p.ab (x,δ)=mixedPhase ht 1 δ := by simpa only [hx] using p.ab_generic x
  let aa:=relativeProfile p.aa p.aa_smooth x _ Haa (phase_even ht 1 0 1) (phase_periodic ht 1 0 1)
  let bb:=relativeProfile p.bb p.bb_smooth x _ Hbb (phase_even ht 0 1 1) (phase_periodic ht 0 1 1)
  let ab:=relativeProfile p.ab p.ab_smooth x _ Hab (mixed_even ht 1) (mixed_periodic ht 1)
  exact corrected_profile_means ht aa bb ab Haa Hbb Hab

/-- Section 5's corrected positive diagonal form, uniformly over all
generic flags and both amplitudes, for every Cheeger time near one. -/
theorem section_five :
    ∃ p : SmoothPhaseProfiles,p.meanA 1=meanAA ∧ p.meanB 1=meanBB ∧
      ∀ᶠ t in 𝓝 (1:ℝ),∃ ht : 0<t,0<p.meanA t ∧ 0<p.meanB t ∧
      ∃ aa bb ab : RelativeFunction,SmoothCorrections (correctionValues aa bb ab) ∧
      ∀ {P : T} {b : Vec} (hp : Equatorial P b), (P.1 ⬝ᵥ P.2)^2<1 → ∀ (A B : ℝ) {G : Family},
      ChartRealizes hp ht ⟨A,B,0,0⟩ (correctionValues aa bb ab) G → ContDiff ℝ ∞ G →
      iteratedDeriv 2 (longitudeMinimum G 1) 0/2=(A*(ex ⬝ᵥ b))^2*p.meanA t+(B*(ey ⬝ᵥ b))^2*p.meanB t := by
  obtain ⟨p⟩:=smooth_profiles_exist
  refine ⟨p,p.means_at_one.1,p.means_at_one.2,?_⟩
  filter_upwards [p.positive_near_one,lt_mem_nhds (show (0:ℝ)<1 by norm_num)] with t ht hpos
  obtain ⟨aa,bb,ab,_,_,_,hf,h⟩:=p.corrected_metric hpos
  exact ⟨hpos,ht.1,ht.2,aa,bb,ab,hf,h⟩

end Petersen.DiagonalAxes
