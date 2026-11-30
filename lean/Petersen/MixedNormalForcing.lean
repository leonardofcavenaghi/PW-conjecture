import Petersen.TiltedPhaseFrame
import Petersen.RelativeExtension
import Petersen.PureCFlat
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # The two mixed normal forcings of the actual metric have zero mean -/

noncomputable section
open Matrix Filter Topology Metric Set
open scoped ContDiff Matrix
namespace Petersen.MixedHalfTurn
open Background Perturbation AngularChart AngularVariation FlatCoordinates MetricFamily
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

abbrev EquivariantCorrections (f : Petersen.Total → CorrectionValues) := ∀ p p',
  Cheeger.ambientPoint p' = bothTurn (Cheeger.ambientPoint p) → f p' = correctionSigns (f p)

/-- Lift the three relative-angle corrections to both spheres. -/
def relativeFields (A B C : ℝ → ℝ) (p : Petersen.Total) : CorrectionValues :=
  ⟨RelativeExtension.extend A p,RelativeExtension.extend B p,RelativeExtension.extend C p,0,0,0⟩

theorem relative_equivariant (A B C : ℝ → ℝ) : EquivariantCorrections (relativeFields A B C) := by
  intro p p' hp
  have h : RelativeExtension.relativeCos p' = RelativeExtension.relativeCos p := by
    change inner ℝ _ _ = inner ℝ _ _
    simp only [Cheeger.inner_coords]; change (Cheeger.ambientPoint p').1 ⬝ᵥ (Cheeger.ambientPoint p').2 = _
    rw [hp]; exact turn_dot _ _
  simp [relativeFields,RelativeExtension.extend,h,correctionSigns]

private theorem param_rotated (p : T) (b : V₃) (x : E₄) : param (bothTurn p) (turn b) x = bothTurn (param p b x) := by
  have h (a : V₃) (s l : ℝ) : sphereVector (turn a) (turn b) s l = turn (sphereVector a b s l) := by
    simp only [sphereVector,circle,map_add,map_smul,turn_cross]
  exact Prod.ext (h _ _ _) (h _ _ _)

private theorem param_rotated_deriv (p : T) (b : V₃) (x u : E₄) :
    fderiv ℝ (param (bothTurn p) (turn b)) x u = bothTurn (fderiv ℝ (param p b) x u) := by
  have he : param (bothTurn p) (turn b) = bothTurn ∘ param p b := funext (param_rotated p b)
  rw [he,fderiv_comp x bothTurn.differentiableAt ((param_smooth p b).differentiable (by simp) _),bothTurn.fderiv]; rfl

def actualField {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues) (s : ℝ)
    (P : T) (b : V₃) (h : Equatorial P b) : MetricField := fun x =>
  (fullForm ht a f s (sphereParam h x)).bilinearComp (fderiv ℝ (param P b) x) (fderiv ℝ (param P b) x)

private theorem actualField_congr {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (s : ℝ) {P P' : T} {b b' : V₃} (h : Equatorial P b) (h' : Equatorial P' b') (hP : P = P') (hb : b = b') :
    actualField ht a f s P b h = actualField ht a f s P' b' h' := by subst P'; subst b'; rfl

theorem actualField_realized {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (s : ℝ) (P : T) (b : V₃) (h : Equatorial P b) (hf : SmoothCorrections f) (hpos : FamilyPositive ht a f s) :
    tensor (actualField ht a f s P b h) = paramTensor (smoothTotal ht a f s hf hpos) (sphereParam h) := by
  funext x u v
  exact (congrArg₂ (fun U W => fullForm ht a f s (sphereParam h x) U W)
    (sphereParam_differential h x u) (sphereParam_differential h x v)).symm

theorem actualField_turn {t : ℝ} (ht : 0<t) (a : Amplitudes) {f : Petersen.Total → CorrectionValues}
    (hf : EquivariantCorrections f) (s : ℝ) {P : T} {b : V₃} (h : Equatorial P b) (h' : Equatorial (bothTurn P) (turn b)) :
    actualField ht a f s (bothTurn P) (turn b) h' = actualField ht (signs a) f s P b h := by
  funext x; apply ContinuousLinearMap.ext; intro u; apply ContinuousLinearMap.ext; intro v
  have hp : Cheeger.ambientPoint (sphereParam h' x) = bothTurn (Cheeger.ambientPoint (sphereParam h x)) := by
    simp only [sphereParam_ambient,param_rotated]
  simp only [actualField,ContinuousLinearMap.bilinearComp_apply,param_rotated_deriv]
  exact fullForm_turn ht a f s hp (hf _ _ hp) _ _

/-- Graph infimum in the actual Schur metric, at the tilted axis and phase. -/
def actualMinimum {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (r : ℝ) (q v : Angle) (s : ℝ) : ℝ :=
  let F := actualField ht a f s (points q v) (axis q) (equatorial q v)
  sInf ((fun n : E₂×E₂ => coordinateCurvature (tensor F) 0
    (Antipodal.longitudeX,n.1) (Antipodal.longitudeY,n.2)) '' closedBall 0 r)

theorem actualMinimum_turn {t : ℝ} (ht : 0<t) (a : Amplitudes) {f : Petersen.Total → CorrectionValues}
    (hf : EquivariantCorrections f) (r : ℝ) (q v : Angle) :
    actualMinimum ht a f r (-q) (v.1+Real.pi,v.2+Real.pi) = actualMinimum ht (signs a) f r q v := by
  funext s
  have hfield : actualField ht a f s _ _ (equatorial (-q) (v.1+Real.pi,v.2+Real.pi)) =
      actualField ht (signs a) f s _ _ (equatorial q v) := by
    let h' : Equatorial (bothTurn (points q v)) (turn (axis q)) := by rw [←points_turn,←axis_neg]; exact equatorial _ _
    exact (actualField_congr ht a f s _ h' (points_turn q v) (axis_neg q)).trans
      (actualField_turn ht a hf s (equatorial q v) h')
  simp only [actualMinimum,hfield]

/-- The `ad` and `bd` entries of the reduced quadratic form, obtained by
polarizing the genuine graph infima for the four signed rays. -/
def actualMixed {t : ℝ} (ht : 0<t) (f : Petersen.Total → CorrectionValues) (A B r : ℝ) (q v : Angle) : ℝ :=
  let C (u d : ℝ) := iteratedDeriv 2 (actualMinimum ht ⟨u*A,u*B,0,d⟩ f r q v) 0/2
  (C 1 1 - C (-1) 1 - C 1 (-1) + C (-1) (-1))/8

theorem actualMixed_turn {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : EquivariantCorrections f)
    (A B r : ℝ) (q v : Angle) : actualMixed ht f A B r (-q) (v.1+Real.pi,v.2+Real.pi) = actualMixed ht f A B r q v := by
  simp only [actualMixed,actualMinimum_turn ht _ hf,signs,one_mul,neg_mul,neg_neg]; ring

/-- The first normal derivative of the mixed coefficient. `axis_speed` gives
its ambient normal velocity as `(w₁,w₂,0)`. -/
def normalForcing {t : ℝ} (ht : 0<t) (f : Petersen.Total → CorrectionValues) (A B r : ℝ) (w v : Angle) :=
  deriv (fun u : ℝ => actualMixed ht f A B r (u • w) v) 0

theorem normalForcing_half_turn {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : EquivariantCorrections f) (A B r : ℝ) (w v : Angle) :
    normalForcing ht f A B r w (v.1+Real.pi,v.2+Real.pi) = -normalForcing ht f A B r w v := by
  have he (u : ℝ) : actualMixed ht f A B r (u • w) (v.1+Real.pi,v.2+Real.pi) = actualMixed ht f A B r ((-u) • w) v := by
    simpa only [neg_smul,neg_neg] using actualMixed_turn ht hf A B r ((-u) • w) v
  simp only [normalForcing,he]; exact (deriv_comp_neg (fun u : ℝ => actualMixed ht f A B r (u • w) v) 0).trans (by rw [neg_zero])

theorem normalForcing_periodic {t : ℝ} (ht : 0<t) (f : Petersen.Total → CorrectionValues)
    (A B r : ℝ) (w : Angle) :
    (∀ y, Function.Periodic (fun x => normalForcing ht f A B r w (x,y)) Fourier.period) ∧
    (∀ x, Function.Periodic (fun y => normalForcing ht f A B r w (x,y)) Fourier.period) := by
  have h (q v v' : Angle) (hp : points q v = points q v') (a : Amplitudes) :
      actualMinimum ht a f r q v = actualMinimum ht a f r q v' := by
    funext s; simp only [actualMinimum,actualField_congr ht a f s (equatorial q v) (equatorial q v') hp rfl]
  constructor <;> intro x y
  · simp only [normalForcing,actualMixed,Fourier.period,fun q a => h q _ _ (points_periodic₁ q y x) a]
  · simp only [normalForcing,actualMixed,Fourier.period,fun q a => h q _ _ (points_periodic₂ q x y) a]

theorem normalForcing_mean_zero {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : EquivariantCorrections f) (A B r : ℝ) (w : Angle) : Fourier.angularMean (normalForcing ht f A B r w) = 0 := by
  have h := Coefficients.torus_mean_zero_of_half_turn (f := fun y x => normalForcing ht f A B r w (x,y))
    (normalForcing_periodic ht f A B r w).1 (fun y x => normalForcing_half_turn ht hf A B r w (x,y))
  unfold Coefficients.angularMean at h
  simp only [intervalIntegral.integral_div] at h
  unfold Fourier.angularMean Fourier.period
  have hπ : 2*Real.pi ≠ 0 := by positivity
  field_simp [hπ] at h ⊢
  exact h

end Petersen.MixedHalfTurn
