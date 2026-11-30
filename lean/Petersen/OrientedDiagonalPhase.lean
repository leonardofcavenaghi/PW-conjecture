import Petersen.CorrectedDiagonalMinimum

/-! # Evaluation of smooth relative-angle corrections in the oriented angular chart -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart AngularVariation FlatCoordinates Filter Topology Metric
open Real (sin cos cos_add cos_sub sin_sub)
open GaugeComparison Certificate.BackgroundJets Coefficients
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total
local notation "Frame" => Background.LatitudeSlice.Axes

/-- The actual relative cosine along the entire torus chart, with the
phase selected by its oriented normal. -/
theorem angular_relative_cos {P : T} {b : Vec} (hp : Equatorial P b) (F : Frame) (δ : ℝ)
    (hP : move F.linear (phasePair δ)=P) (hb : F.linear ez=b) (q : Angle) :
    RelativeExtension.relativeCos (sphereParam hp (angleInclude q))=cos (δ+(q.2-q.1)) := by
  let p:=sphereParam hp (angleInclude q)
  have hp' : Cheeger.ambientPoint p=torusPoint P b q := sphereParam_ambient hp _
  change inner ℝ p.1.val p.2.val=_
  rw [Cheeger.inner_coords]
  change (Cheeger.ambientPoint p).1 ⬝ᵥ (Cheeger.ambientPoint p).2=_
  rw [hp']
  have hr : torusPoint P b q=move F.linear (torusPoint (phasePair δ) ez q) := by
    rw [← hP,← hb]; exact param_rotate F _ _ (angleInclude q)
  rw [hr]
  change F.linear _ ⬝ᵥ F.linear _=_
  rw [F.preserves_dot]
  simp [torusPoint,angleInclude,angleVector,AngularChart.param,sphereVector,circle,phasePair,ex,ez,cross_apply,
    dotProduct,Fin.sum_univ_three,cos_add,cos_sub,sin_sub]
  ring

theorem oriented_second {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (hgen : (P.1 ⬝ᵥ P.2)^2<1) (F : Frame) (δ : ℝ) (hP : move F.linear (phasePair δ)=P) (hb : F.linear ez=b) (W : Axes) :
    let x:=b ⬝ᵥ W.1
    let y:=b ⬝ᵥ W.2
    secondMinimum P b ht W 1=x^2*phaseQuadratic ht 1 0 1 δ+y^2*phaseQuadratic ht 0 1 1 δ+
      2*x*y*mixedPhase ht 1 δ := by
  obtain ⟨r,hr,hQ⟩:=projected_quadratic hp ht (background_growth hp ht hgen)
  have he (V : Axes) : secondMinimum P b ht V r=secondMinimum P b ht V 1 := by
    rw [secondMinimum,secondMinimum,(minimum_radius hp ht hgen V hr zero_lt_one).iteratedDeriv_eq 2]
  have hF (A B : ℝ) : normalizedSecond P b ht r A B=phaseQuadratic ht A B 1 δ := by
    have h := normalized_rotate F (phasePair δ) ez ht 1 A B
    rw [hP,hb,normalized_canonical] at h
    exact (he _).trans h
  simpa only [he,hF,mixedPhase] using hQ W

/-- A relative Fourier correction can be evaluated at the base phase
by its ordinary one-variable second derivative. -/
theorem relative_operator_shift {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t δ : ℝ) :
    Fourier.realCorrection t (fun q : Angle=>f (δ+(q.2-q.1))) 0=
      -(2*(1+2*t)^2)⁻¹*iteratedDeriv 2 f δ := by
  let g (x : ℝ):=f (δ+x)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add contDiff_id)
  rw [show (fun q : Angle=>f (δ+(q.2-q.1)))=(fun q : Angle=>g (q.2-q.1)) from rfl,relative_angle t g hg]
  simp [g,iteratedDeriv_comp_const_add]

end Petersen.DiagonalAxes
