import Petersen.MixedTorusMean

/-! # Half-turn covariance of the original four-amplitude Schur metric -/

noncomputable section
open Matrix
open scoped Matrix
namespace Petersen.MixedHalfTurn
open Background Perturbation Reflection MetricFamily
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

def signs (a : Amplitudes) : Amplitudes := ⟨-a.A,-a.B,a.c,-a.d⟩

/-- Before the mixed corrections are added, their two entries are zero. A
half-turn also covers the completed corrections when those entries are odd. -/
def correctionSigns (f : CorrectionValues) : CorrectionValues := ⟨f.faa,f.fbb,f.fab,-f.ad,-f.bd,f.chi⟩

@[simp] theorem turn_y : turn ey = -ey := by
  have h : ez ⬝ᵥ ey=0 := by norm_num [ez,ey,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  simp [turn_apply,reflect_apply,h]

private theorem dualK (p Z : T) {t : ℝ} (ht : 0<t) (a : V₃) :
    flat (bothTurn p) ht (rotation (bothTurn p) (turn a)) (bothTurn Z) = flat p ht (rotation p a) Z := by
  rw [turnK]; exact turn_metric _ _ _ ht

private theorem dualV (p Z : T) {t : ℝ} (ht : 0<t) (a : V₃) :
    flat (bothTurn p) ht (V (bothTurn p) (turn a)) (bothTurn Z) = flat p ht (V p a) Z := by
  rw [turnV]; exact turn_metric _ _ _ ht

private theorem dualJ (p Z : T) {t : ℝ} (ht : 0<t) (a : V₃) :
    flat (bothTurn p) ht (J (bothTurn p) (turn a)) (bothTurn Z) = flat p ht (J p a) Z := by
  rw [turnJ]; exact turn_metric _ _ _ ht

private theorem dual_neg (p Z u : T) {t : ℝ} (ht : 0<t) : flat p ht (-u) Z = -flat p ht u Z := by
  change metric _ _ (-_) _ = -metric _ _ _ _
  simp only [←Cheeger.ambientForm_apply ht,map_neg,ContinuousLinearMap.neg_apply]

private theorem dual_sign {p : T} {t : ℝ} (ht : 0<t) {w : V₃} (hw : turn w = -w) (Z : T) :
    flat (bothTurn p) ht (rotation (bothTurn p) w) (bothTurn Z) = -flat p ht (rotation p w) Z ∧
    flat (bothTurn p) ht (J (bothTurn p) w) (bothTurn Z) = -flat p ht (J p w) Z ∧
    flat (bothTurn p) ht (V (bothTurn p) w) (bothTurn Z) = -flat p ht (V p w) Z := by
  have hJ : J p (-w) = -J p w := by ext <;> simp [J]
  have hV : V p (-w) = -V p w := by ext <;> simp [V]
  have he : turn (-w) = w := by simp [hw]
  exact ⟨by simpa only [he,map_neg,dual_neg] using dualK p Z ht (-w),
    by simpa only [he,hJ,dual_neg] using dualJ p Z ht (-w),
    by simpa only [he,hV,dual_neg] using dualV p Z ht (-w)⟩

theorem original_coefficients_turn (p X Y : T) {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : CorrectionValues) :
    first (bothTurn p) ht a (bothTurn X) (bothTurn Y) = first p ht (signs a) X Y ∧
    second (bothTurn p) ht a (correctionSigns f) (bothTurn X) (bothTurn Y) = second p ht (signs a) f X Y ∧
    third (bothTurn p) ht (correctionSigns f) (bothTurn X) (bothTurn Y) = third p ht f X Y := by
  let K := fun a => rotation p a
  have he (Z : T) := dual_sign (p:=p) ht turn_x Z
  have hy (Z : T) := dual_sign (p:=p) ht turn_y Z
  have hKz (Z : T) := dualK p Z ht ez
  have hVz (Z : T) := dualV p Z ht ez
  simp only [turn_z] at hKz hVz
  have hsum : (bothTurn p).1+(bothTurn p).2 = turn (p.1+p.2) := (turn.map_add _ _).symm
  have hsub : (bothTurn p).2-(bothTurn p).1 = turn (p.2-p.1) := (turn.map_sub _ _).symm
  have hdot : (bothTurn p).1 ⬝ᵥ (bothTurn p).2 = p.1 ⬝ᵥ p.2 := turn_dot _ _
  have hke : rotation (bothTurn p) ex = -(bothTurn (K ex)) := by
    have h := turnK p ex
    rw [turn_x,map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have hkz : rotation (bothTurn p) ez = bothTurn (K ez) := by simpa only [turn_z] using turnK p ez
  have gKK (u v : T) : metric (bothTurn p) ht (bothTurn u) (bothTurn v) = metric p ht u v := turn_metric _ _ _ ht
  have gneg (P U V : T) : metric P ht U (-V) = -metric P ht U V := (flat P ht U).map_neg V
  have gneg' (P U V : T) : metric P ht (-U) V = -metric P ht U V := dual_neg _ _ _ ht
  have hzz : metric (bothTurn p) ht (rotation (bothTurn p) ez) (rotation (bothTurn p) ez) =
      metric p ht (K ez) (K ez) := by rw [hkz,gKK]
  have hzx : metric (bothTurn p) ht (rotation (bothTurn p) ez) (rotation (bothTurn p) ex) =
      -metric p ht (K ez) (K ex) := by rw [hkz,hke,gneg,gKK]
  have hxx : metric (bothTurn p) ht (rotation (bothTurn p) ex) (rotation (bothTurn p) ex) =
      metric p ht (K ex) (K ex) := by rw [hke,gneg,gneg',neg_neg,gKK]
  simp only [first,second,third,signs,correctionSigns,tensorA,tensorB,sym_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,nsmul_eq_mul,hsum,hsub,hdot,dualK,dualV,
    fun Z=>(he Z).1,fun Z=>(he Z).2.1,fun Z=>(he Z).2.2,fun Z=>(hy Z).1,fun Z=>(hy Z).2.1,fun Z=>(hy Z).2.2,
    hKz,hVz,hzz,hzx,hxx,K]
  and_intros <;> first | trivial | ring

/-- Exact nonlinear covariance, including all three prescribed orders. The
first three correction fields may be arbitrary half-turn invariant fields. -/
theorem fullForm_turn {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues) (s : ℝ)
    {p p' : Petersen.Total} (hp : Cheeger.ambientPoint p' = bothTurn (Cheeger.ambientPoint p))
    (hf : f p' = correctionSigns (f p)) (X Y : T) :
    fullForm ht a f s p' (bothTurn X) (bothTurn Y) = fullForm ht (signs a) f s p X Y := by
  let P := Cheeger.ambientPoint p
  have hp₁ : Cheeger.point p'.1 = turn P.1 := congrArg Prod.fst hp
  have hp₂ : Cheeger.point p'.2 = turn P.2 := congrArg Prod.snd hp
  have hS (u v : T) : prescribedTensor ht a f s p' (bothTurn u) (bothTurn v) =
      prescribedTensor ht (signs a) f s p u v := by
    rw [prescribedTensor_apply,prescribedTensor_apply,hp,hf,turn_metric]
    obtain ⟨h₁,h₂,h₃⟩ := original_coefficients_turn P u v ht a (f p)
    rw [h₁,h₂,h₃]
  have hbase (x y : V₃) : Schur.pair (baseMatrix t a.c s p'.1) (turn x) (turn y) =
      Schur.pair (baseMatrix t (signs a).c s p.1) x y := by
    rw [baseMatrix_pair (a:=a),baseMatrix_pair (a:=signs a),hp₁]
    have ht := turn_cross ez P.1
    rw [turn_z] at ht
    simp only [base,baseRound,←ht,turn_dot,signs,P]; rfl
  have h := complete_turn P X Y (prescribedTensor ht a f s p') (prescribedTensor ht (signs a) f s p)
    (baseMatrix t a.c s p'.1) (baseMatrix t (signs a).c s p.1) hS hbase
  change complete (Cheeger.ambientPoint p') _ _ (bothTurn X) (bothTurn Y) = complete P _ _ X Y
  rw [hp]
  exact h

end Petersen.MixedHalfTurn
