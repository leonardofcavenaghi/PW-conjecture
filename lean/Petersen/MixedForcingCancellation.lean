import Petersen.MixedCorrectionTilt

/-! # Cancellation of the physical mixed normal curvature forcing -/

noncomputable section
open Filter Topology Manifold Matrix
open scoped ContDiff Matrix
namespace Petersen.MixedHalfTurn
open Background Perturbation AngularChart AngularVariation GaugeComparison MetricFamily TorusExtension
local notation "Z" => Angle × Angle

/-- Derivative of the weighted angular operator. The axis weights vanish at zero,
so only the restriction of the scalar fields to the north equator enters. -/
private theorem mixedWeight_speed (t : ℝ) (A B : ℝ) (w z : Angle) {u v : Petersen.Total → ℝ}
    (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v) :
    HasDerivAt (fun s : ℝ => A*(axis (s • w) 0)*(axis (s • w) 2)*tiltCorrection t u (s • w) z +
      B*(axis (s • w) 1)*(axis (s • w) 2)*tiltCorrection t v (s • w) z)
      (A*w.1*Fourier.realCorrection t (u ∘ equatorPoint) z+B*w.2*Fourier.realCorrection t (v ∘ equatorPoint) z) 0 := by
  have hU {U : Petersen.Total → ℝ} (hU : ContMDiff totalModel 𝓘(ℝ) ∞ U) :
      DifferentiableAt ℝ (fun s : ℝ => tiltCorrection t U (s • w) z) 0 :=
    ((tiltCorrection_smooth t hU).comp ((contDiff_id.smul contDiff_const).prodMk contDiff_const)).differentiable (by simp) 0
  have hx := hasDerivAt_pi.mp (axis_speed w) 0
  have hy := hasDerivAt_pi.mp (axis_speed w) 1
  have hz := hasDerivAt_pi.mp (axis_speed w) 2
  simpa [ez,Matrix.cons_val_two,tiltCorrection_zero t hu,tiltCorrection_zero t hv] using
    (((((hx.const_mul A).mul hz).mul (hU hu).hasDerivAt).add ((((hy.const_mul B).mul hz).mul (hU hv).hasDerivAt))))

/-- First derivative of the added term for the full four-amplitude coefficient. -/
theorem tiltedQuadratic_addMixed_speed {t : ℝ} (ht : 0<t) (a : AmplitudeSpace) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) {u v : Petersen.Total → ℝ} (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u)
    (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v) (z w : Angle) :
    HasDerivAt (fun s : ℝ => tiltedQuadratic ht a (smooth_addMixed hf hu hv) (s • w) z-tiltedQuadratic ht a hf (s • w) z)
      (2*(a 0)*(a 3)*w.1*Fourier.realCorrection t (u ∘ equatorPoint) z+
       2*(a 1)*(a 3)*w.2*Fourier.realCorrection t (v ∘ equatorPoint) z) 0 := by
  simp_rw [tiltedQuadratic_addMixed_all ht a hf hu hv]
  simpa [mixedWeight,amplitudes,ex,ey,ez,dotProduct,Fin.sum_univ_three,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,one_mul,zero_mul,zero_add,add_zero] using
    mixedWeight_speed t (2*a 0*a 3) (2*a 1*a 3) w z hu hv

theorem forcing_line {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (A B : ℝ) (w z : Angle) : HasDerivAt (fun s : ℝ => physicalMixed ht hf A B (s • w,z)) (physicalForcing ht hf A B w z) 0 := by
  have hline : HasDerivAt (fun s : ℝ=>(s • w,z)) ((w,0):Z) 0 := by
    apply HasDerivAt.prodMk
    · simpa using (hasDerivAt_id (0:ℝ)).smul_const w
    · exact hasDerivAt_const _ _
  have h := ((physicalMixed_smooth ht hf A B).differentiable (by simp) (0,z)).hasFDerivAt
  have he : HasFDerivAt (physicalMixed ht hf A B) (fderiv ℝ (physicalMixed ht hf A B) (0,z)) ((fun s : ℝ=>(s • w,z)) 0) := by simpa using h
  exact he.comp_hasDerivAt 0 hline

/-- Polarizing the finite correction and differentiating yields the exact additive shift
of the physical A,d and B,d normal covectors, including at exceptional longitudes. -/
theorem physicalForcing_addMixed {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    {u v : Petersen.Total → ℝ} (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v)
    (A B : ℝ) (w z : Angle) :
    physicalForcing ht (smooth_addMixed hf hu hv) A B w z-physicalForcing ht hf A B w z=
      A*w.1*Fourier.realCorrection t (u ∘ equatorPoint) z+B*w.2*Fourier.realCorrection t (v ∘ equatorPoint) z := by
  let h' := smooth_addMixed hf hu hv
  let h := (forcing_line ht h' A B w z).sub (forcing_line ht hf A B w z)
  have he (s : ℝ) : physicalMixed ht h' A B (s • w,z)-physicalMixed ht hf A B (s • w,z)=
      A*(axis (s • w) 0)*(axis (s • w) 2)*tiltCorrection t u (s • w) z +
      B*(axis (s • w) 1)*(axis (s • w) 2)*tiltCorrection t v (s • w) z := by
    let q := s • w
    have H (l d : ℝ) := tiltedQuadratic_addMixed_all ht ![l*A,l*B,0,d] hf hu hv q z
    simp [mixedWeight,amplitudes,ex,ey,ez,dotProduct,Fin.sum_univ_three,Fin.isValue,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,one_mul,zero_mul,zero_add,add_zero] at H
    change (_-_-_+_)/8-(_-_-_+_)/8=_
    linear_combination (H 1 1-H (-1) 1-H 1 (-1)+H (-1) (-1))/8
  have hr := mixedWeight_speed t A B w z hu hv
  exact h.unique (hr.congr_of_eventuallyEq (.of_forall he))

/-- The two torus solutions cancel the true normal derivatives in both mixed
channels at every longitude and for every normal direction. -/
theorem cancel_physical_forcings (N : ℕ) (hN : 0<N) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (he : EquivariantCorrections f) :
    let t := Fourier.parameter N
    let ht : 0<t := by unfold t Fourier.parameter; positivity
    ∃ (u v : Petersen.Total → ℝ) (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v),
      ∀ w z : Angle, physicalForcing ht (smooth_addMixed hf hu hv) 1 0 w z=0 ∧
        physicalForcing ht (smooth_addMixed hf hu hv) 0 1 w z=0 := by
  intro t ht
  obtain ⟨g,u,_,_,hgu,hu,heu,_⟩ := actual_normal_correction N hN hf he 1 0 (1,0)
  obtain ⟨k,v,_,_,hkv,hv,hev,_⟩ := actual_normal_correction N hN hf he 0 1 (0,1)
  have eu : u ∘ equatorPoint=g ∘ angles := funext fun z => heu (angles z)
  have ev : v ∘ equatorPoint=k ∘ angles := funext fun z => hev (angles z)
  refine ⟨u,v,hu,hv,fun w z => ?_⟩
  have ha := physicalForcing_addMixed ht hf hu hv 1 0 w z
  have hb := physicalForcing_addMixed ht hf hu hv 0 1 w z
  have ⟨hx,hy⟩ := physicalForcing_components ht hf z w
  have cx : Fourier.realCorrection t (u ∘ equatorPoint) z= -physicalForcing ht hf 1 0 (1,0) z := by
    rw [eu]; exact congrFun hgu z
  have cy : Fourier.realCorrection t (v ∘ equatorPoint) z= -physicalForcing ht hf 0 1 (0,1) z := by
    rw [ev]; exact congrFun hkv z
  rw [hx,cx,cy] at ha
  rw [hy,cx,cy] at hb
  constructor <;> linarith only [ha,hb]

end Petersen.MixedHalfTurn
