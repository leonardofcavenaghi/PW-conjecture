import Petersen.MixedCorrectionTilt
import Petersen.TiltedReflection

/-! # The diagonal quadratic on the north-axis torus -/

noncomputable section
open Filter Topology Manifold
open scoped ContDiff Matrix
namespace Petersen.MixedHalfTurn
open Background Perturbation MetricFamily AngularVariation AngularChart GaugeComparison DiagonalAxes Certificate.BackgroundJets

/-- On the north torus the diagonal quadratic vanishes for every choice of
scalar corrections. Both horizontal axis weights vanish along the entire torus. -/
theorem diagonal_north_zero {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (A B : ℝ) (z : Angle) : tiltedQuadratic ht ![A,B,0,0] hf 0 z=0 := by
  have hu : Continuous (fun x : Angle=>tiltedQuadratic ht ![A,B,0,0] hf 0 x) :=
    ((tiltedQuadratic_smooth ht _ hf).comp (contDiff_const.prodMk contDiff_id)).continuous
  apply dense_genericPhase.induction (P:=fun x=>tiltedQuadratic ht ![A,B,0,0] hf 0 x=0) _ (isClosed_eq hu continuous_const) z
  intro x hx
  let hp:=equatorial 0 x
  obtain ⟨G,hs,hG⟩:=exists_angular_realization hp ht ⟨A,B,0,0⟩ hf
  rw [tiltedQuadratic_actual ht _ hf 0 x hx (r:=1) zero_lt_one]
  change iteratedDeriv 2 (actualMinimum ht ⟨A,B,0,0⟩ f 1 0 x) 0/2=0
  rw [(actualMinimum_realizes ht hf 1 0 x hG).iteratedDeriv_eq 2]
  obtain ⟨δ,_,he⟩:=corrected_quadratic hp ht (points_generic 0 x hx) hG hf hs
  have hzero : diagonalScalar hp A B f uncorrected=fun _=>0 := by
    funext q
    simp [diagonalScalar,diagonalWeight,ex,ey,ez,dotProduct,Fin.sum_univ_three]
  rw [he,hzero]
  simp [ex,ey,ez,dotProduct,Fin.sum_univ_three,dotProduct_smul,Fourier.realCorrection,iteratedFDeriv_const_of_ne (by decide : 2≠0)]

/-- The diagonal channel also has zero tilt differential after adding both mixed
scalar fields. Those fields have the zero prefactor d on this whole amplitude plane. -/
theorem diagonal_north_contact {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (hi : ReflectionInvariant f) (A B : ℝ) {u v : Petersen.Total → ℝ}
    (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v) (z : Angle) :
    let hf' := smooth_addMixed hf hu hv
    tiltedQuadratic ht ![A,B,0,0] hf' 0 z=0 ∧ fderiv ℝ (fun q=>tiltedQuadratic ht ![A,B,0,0] hf' q z) 0=0 := by
  intro hf'
  refine ⟨diagonal_north_zero ht hf' A B z,?_⟩
  have e (q : Angle) : tiltedQuadratic ht ![A,B,0,0] hf' q z=tiltedQuadratic ht ![A,B,0,0] hf q z := by
    have h := tiltedQuadratic_addMixed_all ht ![A,B,0,0] hf hu hv q z
    exact sub_eq_zero.mp (by simpa [amplitudes,mixedWeight,Matrix.cons_val_three] using h)
  simp_rw [e]
  exact even_fderiv_zero fun q=>by simpa only [neg_zero] using tiltedQuadratic_equator_reflect ht A B 0 0 hf hi q z

end Petersen.MixedHalfTurn
