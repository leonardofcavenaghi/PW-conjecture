import Petersen.QuadraticAmplitudeCoercivity
import Petersen.NorthernTiltBound
import Petersen.MixedForcingCancellation

/-! # The final amplitude and time choices from the equatorial quadratic estimates -/

noncomputable section
open Filter Topology
open scoped ContDiff Matrix
namespace Petersen.CompactPlanes
open AngularVariation AngularChart MetricFamily Perturbation DiagonalAxes Certificate.BackgroundJets
open Background Background.LatitudeSlice MixedHalfTurn GaugeComparison

/-- Contact to order two with zero in the true two-dimensional normal tilt variables. -/
def ZeroTiltJet {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) :=
  ∀ z : Angle, tiltedQuadratic ht v hf 0 z=0 ∧ fderiv ℝ (fun q=>tiltedQuadratic ht v hf q z) 0=0

theorem ZeroTiltJet.north {t : ℝ} {ht : 0<t} {v : AmplitudeSpace} {f : Petersen.Total → CorrectionValues}
    {hf : SmoothCorrections f} (h : ZeroTiltJet ht v hf) : NorthQuadraticBound ht v hf := by
  let A:=2*(1+2*t)
  have hA : 0<A := by dsimp [A]; positivity
  let J := fun (F : LatitudeSlice.Axes) (c s : ℝ) (hc : c^2+s^2=1) => 1/(1+2*t)*flagJet ht v hf F.rotation hc 2/2
  obtain ⟨C,_,hC⟩ := north_tilt_bound (J:=J) (tiltedQuadratic_smooth ht v hf) (fun _ _=>rfl) (fun z=>(h z).1) (fun z=>(h z).2)
  refine ⟨A*C,?_⟩
  intro F hn c s hc
  have hb : 0≤F.b 2 := by simpa [LatitudeSlice.north,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two] using hn
  have hh := mul_le_mul_of_nonneg_left (hC F hb c s hc) hA.le
  have he : A*J F c s hc=flagJet ht v hf F.rotation hc 2 := by dsimp [A,J]; field_simp [show 1+2*t≠0 by linarith]
  rw [←abs_of_pos hA,←abs_mul,he] at hh
  simpa only [abs_of_pos hA,mul_assoc] using hh

theorem ZeroTiltJet.equatorial {t : ℝ} {ht : 0<t} {v : AmplitudeSpace} {f : Petersen.Total → CorrectionValues}
    {hf : SmoothCorrections f} (h : ZeroTiltJet ht v hf) : EquatorialTiltBound ht v hf :=
  equatorialTiltBound_of_tilted ht v hf (tiltedQuadratic_smooth ht v hf) (fun z=>(h z).1) (fun z=>(h z).2)

/-- At the selected time the mixed scalars leave the diagonal inputs unchanged and
make the full reduced quadratic vanish to first order on the north equator. -/
def CorrectedTiltJets (N : ℕ) (ht : 0<Fourier.parameter N) :=
  ∀ aa bb ab : RelativeFunction, SmoothCorrections (correctionValues aa bb ab) →
    ∃ (f : Petersen.Total → CorrectionValues) (hf : SmoothCorrections f),
      (∀ p,(f p).chi=0) ∧ AgreeDiagonal f (correctionValues aa bb ab) ∧
      ∀ c d : ℝ, ZeroTiltJet ht (cubicDirections 1 1 c d) hf

/-- All parameter choices, compact estimates, third-order correction and sign choice
in Section 8 follow from the two indicated second-order equatorial contact identities. -/
theorem main_of_section_six_tilt_jets
    (hpure : ∀ (h₀ : SmoothCorrections uncorrected) (c d : ℝ), ZeroTiltJet (t:=1) zero_lt_one (cdDirection c d) h₀)
    (hcorrected : ∀ (N : ℕ), 0<N → ∀ ht : 0<Fourier.parameter N, CorrectedTiltJets N ht) : ProposedMainTheorem := by
  have h₀ : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  obtain ⟨p,_,_,hnear⟩ := section_five
  obtain ⟨N,hN,⟨hp,ha,hb,aa,bb,ab,hf₀,hLaw⟩,ht,hμ⟩ :=
    torus_cubic_parameter h₀ (fun c d=>(hpure h₀ c d).equatorial) hnear
  obtain ⟨f,hf,hχ,hdiag,hjets⟩ := hcorrected N hN ht aa bb ab hf₀
  have hL : DiagonalLaw ht f (p.meanA _) (p.meanB _) := DiagonalLaw.congr hLaw hf hf₀ hdiag
  obtain ⟨m,hm,hbase⟩ := diagonal_north_coercive ht hf ha hb hL
  obtain ⟨ε,hε,hsmall⟩ := small_quadratic_coercivity ht hf hχ hm hbase (fun c d=>(hjets c d).north)
  obtain ⟨c,d,hc,hd,hμ⟩ := hμ hf hχ ε hε
  exact main_of_quadratic_bound_and_cubic_mean N hN ht _ hf hχ (half_pos hm) (hsmall c d hc hd) hμ

end Petersen.CompactPlanes
