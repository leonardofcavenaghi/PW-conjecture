import Petersen.OrientedDiagonalPhase

/-! # Substitution of the smooth one-dimensional correction functions into the metric -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart AngularVariation Filter Topology Metric
open GaugeComparison Certificate.BackgroundJets Coefficients
open Real (sin cos)
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total

structure RelativeFunction where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  periodic : Function.Periodic toFun (2*Real.pi)
  even : ∀ x,toFun (-x)=toFun x

def RelativeFunction.zero : RelativeFunction :=
  ⟨fun _=>0,contDiff_const,fun _=>rfl,fun _=>rfl⟩

def correctionValues (aa bb ab : RelativeFunction) (p : Petersen.Total) : CorrectionValues :=
  ⟨RelativeExtension.extend aa.toFun p,RelativeExtension.extend bb.toFun p,RelativeExtension.extend ab.toFun p,0,0,0⟩

theorem correctionValues_smooth (aa bb ab : RelativeFunction) : SmoothCorrections (correctionValues aa bb ab) :=
  ⟨RelativeExtension.extend_smooth aa.smooth aa.periodic aa.even,
    RelativeExtension.extend_smooth bb.smooth bb.periodic bb.even,
    RelativeExtension.extend_smooth ab.smooth ab.periodic ab.even,contMDiff_const,contMDiff_const,contMDiff_const⟩

private theorem weighted_operator {P : T} {b : Vec} (hp : Equatorial P b) (F : Background.LatitudeSlice.Axes)
    (δ : ℝ) (hP : move F.linear (phasePair δ)=P) (hb : F.linear ez=b) (aa bb ab : RelativeFunction) (A B t : ℝ) :
    let x:=A*(ex ⬝ᵥ b)
    let y:=B*(ey ⬝ᵥ b)
    let k:= -(2*(1+2*t)^2)⁻¹
    Fourier.realCorrection t (diagonalScalar hp A B (correctionValues aa bb ab) uncorrected) 0=
      x^2*(k*iteratedDeriv 2 aa.toFun δ)+y^2*(k*iteratedDeriv 2 bb.toFun δ)+
        2*x*y*(k*iteratedDeriv 2 ab.toFun δ) := by
  let x:=A*(ex ⬝ᵥ b)
  let y:=B*(ey ⬝ᵥ b)
  let f (z : ℝ):=x^2*aa.toFun z+y^2*bb.toFun z+2*x*y*ab.toFun z
  have h {u : RelativeFunction} (q : Angle) :
      RelativeExtension.extend u.toFun (sphereParam hp (angleInclude q))=u.toFun (δ+(q.2-q.1)) :=
    RelativeExtension.extend_eq_of_relativeCos u.periodic u.even (angular_relative_cos hp F δ hP hb q)
  have he : diagonalScalar hp A B (correctionValues aa bb ab) uncorrected=(fun q : Angle=>f (δ+(q.2-q.1))) := by
    funext q
    simp [diagonalScalar,diagonalWeight,correctionValues,uncorrected,h,f,x,y]
    ring
  have hsm : ContDiff ℝ ∞ f := ((contDiff_const.mul aa.smooth).add (contDiff_const.mul bb.smooth)).add (contDiff_const.mul ab.smooth)
  rw [he,relative_operator_shift (hsm.of_le (by decide))]
  dsimp only [f]
  have hv (u : RelativeFunction) (k : ℝ) : ContDiffAt ℝ 2 (fun z=>k*u.toFun z) δ :=
    (contDiff_const.mul (u.smooth.of_le (by decide))).contDiffAt
  rw [iteratedDeriv_fun_add ((hv aa (x^2)).add (hv bb (y^2))) (hv ab (2*x*y)),
    iteratedDeriv_fun_add (hv aa (x^2)) (hv bb (y^2))]
  simp only [iteratedDeriv_const_mul_field]
  dsimp only [x,y]
  ring

/-- The true minimized curvature has precisely the three corrected
relative-angle profiles. The same three global smooth metric corrections
work on every generic torus and for every pair of amplitudes. -/
theorem corrected_relative_values {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (hgen : (P.1 ⬝ᵥ P.2)^2<1) (aa bb ab : RelativeFunction) (A B : ℝ) {G : Family}
    (hG : ChartRealizes hp ht ⟨A,B,0,0⟩ (correctionValues aa bb ab) G) (hsmG : ContDiff ℝ ∞ G) :
    ∃ δ : ℝ,cos δ=P.1 ⬝ᵥ P.2 ∧ sin δ≠0 ∧
      let x:=A*(ex ⬝ᵥ b)
      let y:=B*(ey ⬝ᵥ b)
      let k:= -(2*(1+2*t)^2)⁻¹
      iteratedDeriv 2 (longitudeMinimum G 1) 0/2=
        x^2*(phaseQuadratic ht 1 0 1 δ+k*iteratedDeriv 2 aa.toFun δ)+
        y^2*(phaseQuadratic ht 0 1 1 δ+k*iteratedDeriv 2 bb.toFun δ)+
        2*x*y*(mixedPhase ht 1 δ+k*iteratedDeriv 2 ab.toFun δ) := by
  obtain ⟨F,δ,hP,hb,hδ⟩:=exists_phase hp
  have hs : sin δ≠0 := by
    intro h
    have he:=Real.cos_sq_add_sin_sq δ
    rw [hδ,h] at he
    linarith
  have hz : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  obtain ⟨H,hH,hIH⟩:=exists_angular_realization hp ht ⟨A,B,0,0⟩ hz
  have hgap:=corrected_minimum_difference hp ht hgen hG hIH (correctionValues_smooth aa bb ab) hz hsmG hH (r:=1) zero_lt_one
  rw [(original_minimum hIH 1).iteratedDeriv_eq 2] at hgap
  change iteratedDeriv 2 (longitudeMinimum G 1) 0/2-secondMinimum P b ht (A • ex,B • ey) 1=_ at hgap
  rw [oriented_second hp ht hgen F δ hP hb,weighted_operator hp F δ hP hb] at hgap
  simp only [dotProduct_smul,smul_eq_mul,dotProduct_comm b ex,dotProduct_comm b ey] at hgap
  exact ⟨δ,hδ,hs,by dsimp only; linear_combination hgap⟩

end Petersen.DiagonalAxes
