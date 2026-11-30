import Petersen.SectionFive
import Petersen.MovingFlagJets

/-! # The Section 5 diagonal form on the actual moving sectional minimum -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart AngularVariation Filter Topology Coefficients
open GaugeComparison Certificate.BackgroundJets BackgroundCurvature CompactPlanes FixedLatitude
open Real (sin cos)
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total
local notation "Frame₃" => Background.LatitudeSlice.Axes

/-- In the pure A,B variation the other three scalar correction functions
are free, including the final prescribed cubic correction. -/
def AgreeDiagonal (f h : Petersen.Total → CorrectionValues) : Prop :=
  ∀ p,(f p).faa=(h p).faa ∧ (f p).fbb=(h p).fbb ∧ (f p).fab=(h p).fab

private theorem longitude_eq_of_agree {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (hgen : (P.1 ⬝ᵥ P.2)^2<1) {A B : ℝ} {f h : Petersen.Total → CorrectionValues} {G H : Family}
    (hG : ChartRealizes hp ht ⟨A,B,0,0⟩ f G) (hH : ChartRealizes hp ht ⟨A,B,0,0⟩ h H)
    (hf : SmoothCorrections f) (hh : SmoothCorrections h) (hsmG : ContDiff ℝ ∞ G) (hsmH : ContDiff ℝ ∞ H)
    (he : AgreeDiagonal f h) :
    iteratedDeriv 2 (longitudeMinimum G 1) 0/2=iteratedDeriv 2 (longitudeMinimum H 1) 0/2 := by
  have hdelta : diagonalScalar hp A B f h=(fun _=>0) := by
    funext q
    obtain ⟨ha,hb,hc⟩:=he (sphereParam hp (angleInclude q))
    simp only [diagonalScalar,diagonalWeight,ha,hb,hc,sub_self]
  have hq:=corrected_minimum_difference hp ht hgen hG hH hf hh hsmG hsmH (r:=1) zero_lt_one
  rw [hdelta] at hq
  apply sub_eq_zero.mp
  simpa [Fourier.realCorrection,iteratedFDeriv_const_of_ne (by decide : 2≠0)] using hq

def DiagonalLaw {t : ℝ} (ht : 0<t) (f : Petersen.Total → CorrectionValues) (ma mb : ℝ) : Prop :=
  ∀ {P : T} {b : Vec} (hp : Equatorial P b),(P.1 ⬝ᵥ P.2)^2<1 → ∀ (A B : ℝ) {G : Family},
    ChartRealizes hp ht ⟨A,B,0,0⟩ f G → ContDiff ℝ ∞ G →
    iteratedDeriv 2 (longitudeMinimum G 1) 0/2=(A*(ex ⬝ᵥ b))^2*ma+(B*(ey ⬝ᵥ b))^2*mb

theorem DiagonalLaw.congr {t : ℝ} {ht : 0<t} {f h : Petersen.Total → CorrectionValues} {ma mb : ℝ}
    (hL : DiagonalLaw ht h ma mb) (hf : SmoothCorrections f) (hh : SmoothCorrections h) (he : AgreeDiagonal f h) :
    DiagonalLaw ht f ma mb := by
  intro P b hp hgen A B G hG hsm
  obtain ⟨H,hsmH,hH⟩:=exists_angular_realization hp ht ⟨A,B,0,0⟩ hh
  exact (longitude_eq_of_agree hp ht hgen hG hH hf hh hsm hsmH he).trans (hL hp hgen A B hH hsmH)

theorem DiagonalLaw.moving {t : ℝ} {ht : 0<t} {f : Petersen.Total → CorrectionValues} {ma mb : ℝ}
    (hL : DiagonalLaw ht f ma mb) (hf : SmoothCorrections f) (A B : ℝ)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g)
    (he : ∀ᶠ q in 𝓝 0,∀ p X Y,(g q).inner p X Y=assembled ht ⟨A,B,0,0⟩ f q p X Y)
    (S : Frame₃) {c s : ℝ} (hcs : c^2+s^2=1) (M : SectionalMinimum ht g S.rotation c s) :
    ∀ᶠ k in 𝓝 (centralFlag c s),k∈validFlags →
      partialTime 2 M.value (0,k)=2*(1+2*t)*((A*(ex ⬝ᵥ S.linear k.2.1))^2*ma+(B*(ey ⬝ᵥ S.linear k.2.1))^2*mb) := by
  let β (b : Vec) := 2*(1+2*t)*((A*(ex ⬝ᵥ b))^2*ma+(B*(ey ⬝ᵥ b))^2*mb)
  have hbg : ∀ p X Y,(g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y :=
    fun p X Y=>(he.self_of_nhds p X Y).trans (assembled_zero ht _ _ p X Y)
  apply nearby_jets_of_centered hg hbg 2 β _ S hcs M
  intro F a d hu N
  apply centered_jet_of_generic hg hbg F.rotation 2 (β F.b) _ hu N
  intro δ hd K
  let Q := move F.linear (Certificate.CheegerCurvature.center (cos δ) (sin δ))
  let b:=F.linear ez
  let hp:=rotated_equatorial F (center_equatorial (Real.cos_sq_add_sin_sq δ))
  obtain ⟨G,hG,hchart⟩:=hg (sphereParam hp) (sphereParam_smooth hp)
  have hr : ChartRealizes hp ht ⟨A,B,0,0⟩ f G := by
    filter_upwards [he] with q hq x U V
    exact (congrFun (congrFun (congrFun (hchart q) x) U) V).trans (hq _ _ _)
  have hdot : Q.1 ⬝ᵥ Q.2=cos δ := by
    change F.linear _ ⬝ᵥ F.linear _=_
    rw [F.preserves_dot]
    simp [Certificate.CheegerCurvature.center,dotProduct,Fin.sum_univ_three]
  have hgen : (Q.1 ⬝ᵥ Q.2)^2<1 := by rw [hdot]; nlinarith [Real.cos_sq_add_sin_sq δ,sq_pos_of_ne_zero hd]
  have hd₁:=hL hp hgen A B hr hG
  have hd₂:= (corrected_angular_minimum_jets ht (Real.cos_sq_add_sin_sq δ) hd F ⟨A,B,0,0⟩ hf hg K he hG
    (Eventually.of_forall hchart) (r:=1) zero_lt_one).1
  change iteratedDeriv 2 (longitudeMinimum G 1) 0/2=(A*(ex ⬝ᵥ b))^2*ma+(B*(ey ⬝ᵥ b))^2*mb at hd₁
  rw [hd₂,show b=F.b from F.linear_b] at hd₁
  field_simp [show 1+2*t≠0 by linarith] at hd₁
  dsimp only [β]
  linear_combination hd₁

/-- At all nearby times, Section 5 controls the actual stationary
sectional curvature jets on every valid flag, including both alignments. -/
theorem SmoothPhaseProfiles.corrected_moving (p : SmoothPhaseProfiles) {t : ℝ} (ht : 0<t) :
    ∃ aa bb ab : RelativeFunction,SmoothCorrections (correctionValues aa bb ab) ∧
      ∀ f, SmoothCorrections f → AgreeDiagonal f (correctionValues aa bb ab) → ∀ A B (g : ℝ → TotalMetric),
      ChartsRegular g → (∀ᶠ q in 𝓝 0,∀ x U V,(g q).inner x U V=assembled ht ⟨A,B,0,0⟩ f q x U V) →
      ∀ (S : Frame₃) (c s : ℝ) (h : c^2+s^2=1) (M : SectionalMinimum ht g S.rotation c s),
      ∀ᶠ k in 𝓝 (centralFlag c s),k∈validFlags → partialTime 2 M.value (0,k)=
        2*(1+2*t)*((A*(ex ⬝ᵥ S.linear k.2.1))^2*p.meanA t+(B*(ey ⬝ᵥ S.linear k.2.1))^2*p.meanB t) := by
  obtain ⟨aa,bb,ab,_,_,_,hf,hL⟩:=p.corrected_metric ht
  refine ⟨aa,bb,ab,hf,?_⟩
  intro f hF he A B g hg hreal S c s h M
  exact DiagonalLaw.moving (DiagonalLaw.congr hL hF hf he) hF A B hg hreal S h M

/-- The two positive means supply a uniform multiple of the squared
distance of the normal axis from the two polar directions. -/
theorem diagonal_coercivity (ma mb A B : ℝ) (b : Vec) :
    min (A^2*ma) (B^2*mb)*(b 0^2+b 1^2)≤
      (A*(ex ⬝ᵥ b))^2*ma+(B*(ey ⬝ᵥ b))^2*mb := by
  have hx : ex ⬝ᵥ b=b 0 := by simp [ex,dotProduct,Fin.sum_univ_three]
  have hy : ey ⬝ᵥ b=b 1 := by simp [ey,dotProduct,Fin.sum_univ_three]
  rw [hx,hy,mul_add]
  have he:=mul_le_mul_of_nonneg_right (min_le_left (A^2*ma) (B^2*mb)) (sq_nonneg (b 0))
  have hf:=mul_le_mul_of_nonneg_right (min_le_right (A^2*ma) (B^2*mb)) (sq_nonneg (b 1))
  nlinarith only [add_le_add he hf]

/-- For an oriented flag in the northern hemisphere, any coercive
quadratic jet can vanish only at the physical north pole. -/
theorem north_of_coercive_zero (F : Frame₃) (hn : 0≤F.b ⬝ᵥ Background.LatitudeSlice.north)
    {e q : ℝ} (he : 0<e) (hbound : e*(F.b 0^2+F.b 1^2)≤q) (hq : q=0) : F.b=ez := by
  have hzero : F.b 0^2+F.b 1^2=0 := by
    rw [hq] at hbound
    exact le_antisymm (nonpos_of_mul_nonpos_right hbound he) (by positivity)
  have hx : F.b 0=0 := by nlinarith [sq_nonneg (F.b 1)]
  have hy : F.b 1=0 := by nlinarith [sq_nonneg (F.b 0)]
  have hz : 0≤F.b 2 := by simpa [Background.LatitudeSlice.north,dotProduct,Fin.sum_univ_three] using hn
  have hu:=F.b_unit
  simp [lengthSq,dotProduct,Fin.sum_univ_three,hx,hy] at hu
  have h₁ : F.b 2=1 := by nlinarith
  ext i; fin_cases i <;> simp [ez,hx,hy,h₁]


end Petersen.DiagonalAxes
