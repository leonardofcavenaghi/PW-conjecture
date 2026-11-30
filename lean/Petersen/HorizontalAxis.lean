import Petersen.DiagonalAxisSchur
import Petersen.AmplitudeCurvature

/-! # The pure perturbation with the horizontal rotation axis as a vector parameter -/

noncomputable section
namespace Petersen.HorizontalAxis
open Perturbation Background MetricFamily Matrix
open scoped Matrix
local notation "T" => Background.Total

/-- The vector w includes the magnitude of the manuscript's d amplitude. -/
def first (p : T) {t : ℝ} (ht : 0<t) (c : ℝ) (w : Vec) : Tensor :=
  let K a := flat p ht (rotation p a)
  c • sym (K ez) (K ez) + sym (K w) (flat p ht (V p ez))

def second (p : T) {t : ℝ} (ht : 0<t) (c : ℝ) (w : Vec) : Tensor :=
  let K a := flat p ht (rotation p a)
  let G a b := metric p ht (rotation p a) (rotation p b)
  let Z := flat p ht (V p ez)
  (c^2*G ez ez) • sym (K ez) (K ez) + (G w w/4) • sym Z Z +
    (c*G ez w) • sym (K ez) Z

def prescribed (p : T) {t : ℝ} (ht : 0<t) (c : ℝ) (w : Vec) (q : ℝ) : Tensor :=
  (Cheeger.ambientForm t p).toLinearMap₁₂ + q • first p ht c w + q^2 • second p ht c w

def form (p : T) {t : ℝ} (ht : 0<t) (c : ℝ) (w : Vec) (q : ℝ) : T →L[ℝ] T →L[ℝ] ℝ :=
  let F := prescribed p ht c w q
  let B := DiagonalAxes.mixed p.2 F
  let C := DiagonalAxes.vertical p.2 F
  blockCLM (Schur.upperBlock (baseTensor t c q p.1).toMatrix' B C) B C

private theorem metric_smul_left (p x y : T) {t : ℝ} (ht : 0<t) (r : ℝ) :
    metric p ht (r • x) y = r*metric p ht x y := by
  rw [metric_symmetric p ht (r • x),metric_symmetric p ht x]
  exact (flat p ht y).map_smul r x

private theorem flat_smul_left (p x y : T) {t : ℝ} (ht : 0<t) (r : ℝ) :
    flat p ht (r • x) y = r*flat p ht x y := metric_smul_left p x y ht r

private theorem metric_smul_right (p x y : T) {t : ℝ} (ht : 0<t) (r : ℝ) :
    metric p ht x (r • y) = r*metric p ht x y := (flat p ht x).map_smul r y

theorem coefficients_smul (p : T) {t : ℝ} (ht : 0<t) (c : ℝ) (w : Vec) (q : ℝ) (X Y : T) :
    first p ht (q*c) (q • w) X Y = q * first p ht c w X Y ∧
    second p ht (q*c) (q • w) X Y = q^2 * second p ht c w X Y := by
  simp only [first,second,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,sym_apply,map_smul,
    flat_smul_left,metric_smul_left,metric_smul_right]
  constructor <;> ring

theorem prescribed_ray (p : T) {t : ℝ} (ht : 0<t) (c : ℝ) (w : Vec) (q : ℝ) :
    prescribed p ht (q*c) (q • w) 1 = prescribed p ht c w q := by
  apply LinearMap.ext; intro X; apply LinearMap.ext; intro Y
  simp only [prescribed,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    (coefficients_smul p ht c w q X Y).1,(coefficients_smul p ht c w q X Y).2,one_pow,one_mul]

theorem form_ray (p : T) {t : ℝ} (ht : 0<t) (c : ℝ) (w : Vec) (q : ℝ) :
    form p ht (q*c) (q • w) 1 = form p ht c w q := by
  have he : baseTensor t (q*c) 1 p.1 = baseTensor t c q p.1 := by
    apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; simp only [baseTensor_apply,base]; ring
  simp only [form,prescribed_ray,he]

theorem prescribed_ex (p : Petersen.Total) {t : ℝ} (ht : 0<t) (c d q : ℝ)
    (f : Petersen.Total → CorrectionValues) (hχ : (f p).chi=0) :
    prescribed (Cheeger.ambientPoint p) ht c (d • ex) q = prescribedTensor ht ⟨0,0,c,d⟩ f q p := by
  apply LinearMap.ext; intro X; apply LinearMap.ext; intro Y
  simp only [prescribed,prescribedTensor_apply,first,second,Perturbation.first,Perturbation.second,third,hχ,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,sym_apply,map_smul,flat_smul_left,metric_smul_left,
    metric_smul_right,ContinuousLinearMap.toLinearMap₁₂_apply,Cheeger.ambientForm_apply ht,zero_smul,zero_pow (by decide : 2≠0),zero_mul,mul_zero,
    zero_add,add_zero,LinearMap.zero_apply]
  ring

theorem form_ex (p : Petersen.Total) {t : ℝ} (ht : 0<t) (c d q : ℝ)
    (f : Petersen.Total → CorrectionValues) (hχ : (f p).chi=0) :
    form (Cheeger.ambientPoint p) ht c (d • ex) q = fullForm ht ⟨0,0,c,d⟩ f q p := by
  rw [form,prescribed_ex p ht c d q f hχ]
  rfl

end Petersen.HorizontalAxis
