import Petersen.MixedGaugeParity
import Petersen.AssembledFirstVariation

/-! # Contraction against the d-channel in the genuine background vertical inverse -/

noncomputable section
open Matrix
open scoped Matrix Manifold ContDiff
namespace Petersen.GaugeComparison
open Background Perturbation MetricFamily
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

def horizontalAngular (p : T) (b : V₃) (t u : ℝ) := angular p b u (t/(1+t)*u)
def horizontalScale (t u : ℝ) := u/(2*(1+t))

theorem horizontal_duals {p : T} {b : V₃} (hq : Equatorial p b) {t : ℝ} (ht : 0<t) (w : V₃) (u : ℝ) :
    flat p ht (rotation p w) (horizontalAngular p b t u) = horizontalScale t u*(w ⬝ᵥ b) ∧
    flat p ht (V p w) (horizontalAngular p b t u) = 0 := by
  simp only [horizontalAngular,horizontalScale,rotation_flat_angular hq ht,V_flat_angular hq ht]
  constructor <;> field_simp [show 1+t ≠ 0 by linarith,show 1+2*t ≠ 0 by linarith] <;> ring

def cTerm (p : T) {t : ℝ} (ht : 0<t) (z : V₃) := sym (flat p ht (rotation p z)) (flat p ht (rotation p z))
def dTerm (p : T) {t : ℝ} (ht : 0<t) (w z : V₃) := sym (flat p ht (rotation p w)) (flat p ht (V p z))

theorem horizontal_rows {p : T} {b : V₃} (hq : Equatorial p b) {t : ℝ} (ht : 0<t) (w z : V₃) (u : ℝ) (X : T) :
    cTerm p ht z (horizontalAngular p b t u) X = horizontalScale t u*(z ⬝ᵥ b)*flat p ht (rotation p z) X ∧
    dTerm p ht w z (horizontalAngular p b t u) X = (horizontalScale t u*(w ⬝ᵥ b)/2)*flat p ht (V p z) X := by
  simp only [cTerm,dTerm,sym_apply,(horizontal_duals hq ht _ _).1,(horizontal_duals hq ht _ _).2]; constructor <;> ring

def verticalRow (p : Petersen.Total) (U : T) (F : Tensor) : Components :=
  fun i => F U (0,Cheeger.sphereDifferential p.2 (sphereFrame i))

private theorem frame_decomp (x : E₂) : x = ∑ i, x i • sphereFrame i := by
  ext j; fin_cases j <;> simp [sphereFrame,Fin.sum_univ_two,EuclideanSpace.basisFun_apply ]

theorem verticalRow_pair (p : Petersen.Total) (U : T) (F : Tensor) (x : E₂) :
    verticalRow p U F ⬝ᵥ components x = F U (0,Cheeger.sphereDifferential p.2 x) := by
  have h : (0,Cheeger.sphereDifferential p.2 x) = ∑ i, x i • ((0,Cheeger.sphereDifferential p.2 (sphereFrame i)) : T) := by
    apply Prod.ext
    · simp
    · change _ = (∑ i, x i • ((0,Cheeger.sphereDifferential p.2 (sphereFrame i)) : T)).2
      conv_lhs => rw [frame_decomp x]
      let D : E₂ →L[ℝ] V₃ := Cheeger.sphereDifferential p.2
      simp [Fin.sum_univ_two]
      exact (D.map_add _ _).trans (congrArg₂ (· + ·) (D.map_smul _ _) (D.map_smul _ _))
  rw [h,map_sum]; simp only [map_smul,smul_eq_mul,verticalRow,components,dotProduct]; apply Finset.sum_congr rfl; intro i _; ring

private theorem vertical_mul (p : Petersen.Total) {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues) (x : E₂) (i : Fin 2) :
    ((verticalBlock ht a f 0 p) *ᵥ components x) i =
      metric (Cheeger.ambientPoint p) ht (0,Cheeger.sphereDifferential p.2 (sphereFrame i)) (0,Cheeger.sphereDifferential p.2 x) := by
  let P := Cheeger.ambientPoint p
  let U : T := (0,Cheeger.sphereDifferential p.2 (sphereFrame i))
  let F := (Cheeger.ambientForm t P).toLinearMap₁₂
  rw [←Cheeger.ambientForm_apply ht]
  change (verticalBlock ht a f 0 p) i ⬝ᵥ components x = F U _
  rw [←verticalRow_pair]
  apply congrArg (· ⬝ᵥ components x)
  funext j
  simp only [verticalBlock,of_apply,prescribed_zero,Cheeger.totalPair,verticalRow,Cheeger.ambientD]
  change metric _ ht (Cheeger.sphereDifferential p.1 0,_) (Cheeger.sphereDifferential p.1 0,_) = Cheeger.ambientForm t P U _
  rw [map_zero,Cheeger.ambientForm_apply ht]; rfl

theorem schur_row_contraction (p : Petersen.Total) {t : ℝ} (ht : 0<t) (a : Amplitudes)
    (f : Petersen.Total → CorrectionValues) (F D : Tensor) (U W : T) (z : V₃) (k : ℝ)
    (hz : Cheeger.point p.2 ⬝ᵥ z = 0)
    (hD : ∀ v, D W (0,v) = k*metric (Cheeger.ambientPoint p) ht (0,z) (0,v)) :
    Schur.pair (verticalBlock ht a f 0 p)⁻¹ (verticalRow p U F) (verticalRow p W D) = k*F U (0,z) := by
  let C := verticalBlock ht a f 0 p
  obtain ⟨x,hx⟩ := (Cheeger.mem_range_sphereDifferential p.2 z).mpr hz
  change Cheeger.sphereDifferential p.2 x = z at hx
  have he : verticalRow p W D = k • (C *ᵥ components x) := by
    funext i
    change D W (0,_) = k*((C *ᵥ components x) i)
    rw [hD,vertical_mul,hx]; exact congrArg (k*·) (metric_symmetric _ _ _ _)
  change _ ⬝ᵥ (C⁻¹ *ᵥ _) = k*F U _
  rw [he,Matrix.mulVec_smul,mulVec_mulVec,C.nonsing_inv_mul (vertical_zero_positive ht a (f:=f) p).isUnit_det,one_mulVec,
    dotProduct_smul,verticalRow_pair,hx]; rfl

/-- This is the inverse in the actual frame of §3. Raising the d-row is
possible without differentiating an inverse even at a diagonal flag. -/
theorem schur_d_contraction (p : Petersen.Total) {b : V₃} (hq : Equatorial (Cheeger.ambientPoint p) b)
    {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues) (w z : V₃) (U : T) (u : ℝ) (F : Tensor) :
    let P := Cheeger.ambientPoint p
    Schur.pair (verticalBlock ht a f 0 p)⁻¹ (verticalRow p U F)
      (verticalRow p (horizontalAngular P b t u) (dTerm P ht w z)) =
      (horizontalScale t u*(w ⬝ᵥ b)/2)*F U (V P z) := by
  apply schur_row_contraction p ht a f _ _ U _ _ _ (dot_cross_self _ _)
  exact fun v => (horizontal_rows hq ht w z u (0,v)).2

end Petersen.GaugeComparison
