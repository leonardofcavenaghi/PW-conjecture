import Petersen.MixedHalfTurnSchur

/-! # The actual mixed graph coefficients have zero torus mean -/

noncomputable section
open Matrix Filter Topology Metric Set
open scoped Matrix ContDiff
namespace Petersen.MixedHalfTurn
open Background Perturbation AngularChart AngularVariation FlatCoordinates
local notation "T" => Background.Total

def field (p : T) {t : ℝ} (ht : 0<t) (Q : T → Tensor) (A B d s : ℝ) : MetricField := fun x =>
  (form (param p ez x) ht Q A B d s).bilinearComp (fderiv ℝ (param p ez) x) (fderiv ℝ (param p ez) x)

theorem field_turn (Q : T → Tensor) (hQ : ∀ p u v, Q (bothTurn p) (bothTurn u) (bothTurn v) = Q p u v)
    (p : T) {t : ℝ} (ht : 0<t) (A B d s : ℝ) :
    field (bothTurn p) ht Q A B d s = field p ht Q A B (-d) s := by
  funext x; apply ContinuousLinearMap.ext; intro a; apply ContinuousLinearMap.ext; intro b
  simp only [field,ContinuousLinearMap.bilinearComp_apply,param_turn,deriv_param_turn,form_turn Q hQ]

/-- The true coordinate curvature of the Schur-completed normalized mixed
test, with its plane variables minimized on a fixed ball. -/
def minimum (p : T) {t : ℝ} (ht : 0<t) (Q : T → Tensor) (A B d r s : ℝ) : ℝ :=
  sInf ((fun v : E₂×E₂ => coordinateCurvature (tensor (field p ht Q A B d s)) 0
    (Antipodal.longitudeX,v.1) (Antipodal.longitudeY,v.2)) '' closedBall 0 r)

def phases (a b : ℝ) : T := (![Real.cos a,Real.sin a,0],![Real.cos b,Real.sin b,0])

theorem phases_turn (a b : ℝ) : phases (a+Real.pi) (b+Real.pi) = bothTurn (phases a b) := by
  have h (q : ℝ) : turn ![Real.cos q,Real.sin q,0] = -![Real.cos q,Real.sin q,0] := by
    rw [turn_apply,Reflection.reflect_apply]
    have hd : ez ⬝ᵥ ![Real.cos q,Real.sin q,0] = 0 := by
      norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
    rw [hd,mul_zero,zero_smul,sub_zero]
  change _ = (turn ![Real.cos a,Real.sin a,0],turn ![Real.cos b,Real.sin b,0])
  rw [h,h]; apply Prod.ext <;> ext i <;> fin_cases i <;> simp [phases]

theorem phases_periodic_fst (a b : ℝ) : phases (a+2*Real.pi) b = phases a b := by simp [phases]
theorem phases_periodic_snd (a b : ℝ) : phases a (b+2*Real.pi) = phases a b := by simp [phases]

/-- Polarization in the normalized odd ab-channel and the principal d
channel. Setting (A,B) to (1,0) and (0,1) gives the two forcing channels. -/
def forcing {t : ℝ} (ht : 0<t) (Q : T → Tensor) (A B r : ℝ) (q : Angle) : ℝ :=
  let C (d : ℝ) := iteratedDeriv 2 (minimum (phases q.1 q.2) ht Q A B d r) 0/2
  (C 1-C (-1))/4

theorem forcing_half_turn {t : ℝ} (ht : 0<t) (Q : T → Tensor)
    (hQ : ∀ p u v, Q (bothTurn p) (bothTurn u) (bothTurn v) = Q p u v) (A B r a b : ℝ) :
    forcing ht Q A B r (a+Real.pi,b+Real.pi) = -forcing ht Q A B r (a,b) := by
  have he (p : T) (d : ℝ) : minimum (bothTurn p) ht Q A B d r = minimum p ht Q A B (-d) r := by
    funext s; simp only [minimum,field_turn Q hQ]
  simp only [forcing,phases_turn,he,neg_neg]; ring

theorem forcing_periodic {t : ℝ} (ht : 0<t) (Q : T → Tensor) (A B r : ℝ) :
    (∀ y, Function.Periodic (fun x => forcing ht Q A B r (x,y)) Fourier.period) ∧
    (∀ x, Function.Periodic (fun y => forcing ht Q A B r (x,y)) Fourier.period) := by
  constructor <;> intro x y <;> simp only [forcing,Fourier.period,phases_periodic_fst,phases_periodic_snd]

theorem forcing_mean_zero {t : ℝ} (ht : 0<t) (Q : T → Tensor)
    (hQ : ∀ p u v, Q (bothTurn p) (bothTurn u) (bothTurn v) = Q p u v) (A B r : ℝ) :
    Fourier.angularMean (forcing ht Q A B r) = 0 := by
  have h := Coefficients.torus_mean_zero_of_half_turn (f := fun y x => forcing ht Q A B r (x,y))
    (forcing_periodic ht Q A B r).1 (fun y x => forcing_half_turn ht Q hQ A B r x y)
  unfold Coefficients.angularMean at h
  simp only [intervalIntegral.integral_div] at h
  unfold Fourier.angularMean Fourier.period
  have hπ : 2*Real.pi ≠ 0 := by positivity
  field_simp [hπ] at h ⊢
  exact h

/-- Section 7's torus equation with right-hand side given by the polarized
curvature forcing. The only regularity hypothesis is smoothness of the
chosen representative of the reduced coefficient. -/
theorem forcing_correction (N : ℕ) (hN : 0<N) {t : ℝ} (ht : 0<t) (Q : T → Tensor)
    (hQ : ∀ p u v, Q (bothTurn p) (bothTurn u) (bothTurn v) = Q p u v) (A B r : ℝ)
    (hs : ContDiff ℝ ∞ (forcing ht Q A B r)) :
    ∃! f : Angle → ℝ, ContDiff ℝ ∞ f ∧
      (∀ y, Function.Periodic (fun x => f (x,y)) Fourier.period) ∧
      (∀ x, Function.Periodic (fun y => f (x,y)) Fourier.period) ∧
      Fourier.angularMean f = 0 ∧ Fourier.realCorrection (Fourier.parameter N) f = -(forcing ht Q A B r) := by
  apply Fourier.existsUnique_real_solution N hN hs.neg
  · exact fun y x => congrArg Neg.neg ((forcing_periodic ht Q A B r).1 y x)
  · exact fun x y => congrArg Neg.neg ((forcing_periodic ht Q A B r).2 x y)
  · have h := forcing_mean_zero ht Q hQ A B r
    simpa [Fourier.angularMean,neg_mul,mul_neg] using congrArg Neg.neg h

end Petersen.MixedHalfTurn
