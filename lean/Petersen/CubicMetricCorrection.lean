import Petersen.AssembledSecondDifference

/-! # The cubic scalar correction in the assembled submersion metric -/

noncomputable section
namespace Petersen.MetricFamily
open Background Perturbation Matrix Filter Topology Manifold
open scoped Matrix ContDiff

/-- Replace only the correction multiplying the prescribed third tensor. -/
def withChi (f : Petersen.Total → CorrectionValues) (χ : Petersen.Total → ℝ) (p : Petersen.Total) :
    CorrectionValues := { f p with chi := χ p }

theorem smooth_withChi {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    {χ : Petersen.Total → ℝ} (hχ : ContMDiff totalModel 𝓘(ℝ) ∞ χ) :
    SmoothCorrections (withChi f χ) := ⟨hf.faa,hf.fbb,hf.fab,hf.ad,hf.bd,hχ⟩

/-- Changing the cubic correction leaves the quadratic metric jet fixed,
and changes the cubic coefficient of the full metric by the prescribed
vertical tensor on all pairs of tangent vectors. -/
theorem assembled_cubic_correction {t : ℝ} (ht : 0<t) (a : Amplitudes)
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    {χ : Petersen.Total → ℝ} (hχ : ContMDiff totalModel 𝓘(ℝ) ∞ χ)
    (p : Petersen.Total) (X Y : E₄) :
    let g := withChi f χ
    let P := Cheeger.ambientPoint p
    let D := Cheeger.ambientD p
    (iteratedDeriv 2 (fun s => assembled ht a g s p X Y) 0 =
      iteratedDeriv 2 (fun s => assembled ht a f s p X Y) 0) ∧
    (iteratedDeriv 3 (fun s => assembled ht a g s p X Y) 0/6 -
      iteratedDeriv 3 (fun s => assembled ht a f s p X Y) 0/6 =
      (χ p-(f p).chi) * sym (flat P ht (V P ez)) (flat P ht (V P ez)) (D X) (D Y)) := by
  let g := withChi f χ
  let hg := smooth_withChi hf hχ
  let D := Cheeger.ambientD p
  let P := Cheeger.ambientPoint p
  have hsecond (U V : Background.Total) : second P ht a (g p) U V=second P ht a (f p) U V := rfl
  constructor
  · have e := assembled_second_difference ht a hg hf p X Y
    change _ - _ = second P ht a (g p) _ _ - second P ht a (f p) _ _ at e
    rw [hsecond,sub_self] at e
    change iteratedDeriv 2 (fun s => assembled ht a g s p X Y) 0 = _
    linarith
  let K := backgroundShift ht a f p
  let J := metricCoefficient 3 ht a g p-metricCoefficient 3 ht a f p
  let H := (third P ht (g p)-third P ht (f p)).comp D.toLinearMap D.toLinearMap
  have hv : verticalBlock ht a g 0 p=verticalBlock ht a f 0 p := by ext i j; simp [verticalBlock,prescribed_zero]
  have hm : mixedBlock ht a g 0 p=mixedBlock ht a f 0 p := by ext i j; simp [mixedBlock,prescribed_zero]
  have hK : backgroundShift ht a g p=K := by simp only [K,backgroundShift,hv,hm]
  have hd₁ : coeff (adaptedMixedBlock ht a g p) 1=coeff (adaptedMixedBlock ht a f p) 1 := by
    ext i j
    have e := adaptedMixed_coeff ht a g p i j (1:Fin 4)
    refine e.trans ?_
    have h := (adaptedMixed_coeff ht a f p i j (1:Fin 4)).symm
    simpa only [hK,K,g,withChi] using h
  have hd₂ : coeff (adaptedMixedBlock ht a g p) 2=coeff (adaptedMixedBlock ht a f p) 2 := by
    ext i j
    have e := adaptedMixed_coeff ht a g p i j (2:Fin 4)
    refine e.trans ?_
    have h := (adaptedMixed_coeff ht a f p i j (2:Fin 4)).symm
    simpa only [hK,K,g,withChi] using h
  have hc₁ : coeff (fun s => verticalBlock ht a g s p) 1=coeff (fun s => verticalBlock ht a f s p) 1 := by
    ext i j
    exact (vertical_coeff ht a g p i j (1:Fin 4)).trans (vertical_coeff ht a f p i j (1:Fin 4)).symm
  have hhor : coeff (horizontalBlock ht a g p) 3=coeff (horizontalBlock ht a f p) 3 := by
    rw [(assembled_horizontal_coefficients ht a g p).2.2,(assembled_horizontal_coefficients ht a f p).2.2,
      hd₁,hd₂,hc₁]
    simp only [hv]
  have hH (i j : Fin 2) : J (graphFrame K i) (graphFrame K j)=H (graphFrame K i) (graphFrame K j) := by
    let e := graphFrame K
    let v (i : Fin 2) := Cheeger.sphereDifferential p.1 (sphereFrame i)
    have heq (i : Fin 2) : D (e i) = lift P t (v i) :=
      (Cheeger.horizontal_graph ht p (e i)).1 (graphFrame_horizontal ht a f p i)
    have hdz (i : Fin 2) : flat P ht (V P ez) (D (e i)) = 0 := by
      rw [heq]; change metric P ht (V P ez) (lift P t (v i))=0
      have htan : P.1 ⬝ᵥ v i=0 := (Cheeger.ambientD_tangent p (e i)).1
      rw [metric_symmetric,lift_pair P ht (Cheeger.point_unit p.1) _ htan]
      simp [V]
    have hj : metricCoefficient 3 ht a g p (e i) (e j)=metricCoefficient 3 ht a f p (e i) (e j) := by
      rw [←assembled_coefficient_form 3 ht a g hg,←assembled_coefficient_form 3 ht a f hf]
      simpa only [coeff,horizontalBlock,Matrix.of_apply,hK] using congrArg (fun M : Block => M i j) hhor
    change metricCoefficient 3 ht a g p (e i) (e j) - metricCoefficient 3 ht a f p (e i) (e j) =
      third P ht (g p) (D (e i)) (D (e j)) - third P ht (f p) (D (e i)) (D (e j))
    simp [hj,third,sym_apply,hdz]
  have e := paired_frame_ext K J H
    (fun U z => congrArg₂ (·-·) (metricCoefficient_vertical 3 ht a g hg p U z)
      (metricCoefficient_vertical 3 ht a f hf p U z))
    (fun U Z => congrArg₂ (·-·) (metricCoefficient_symm 3 ht a g hg p U Z)
      (metricCoefficient_symm 3 ht a f hf p U Z))
    (fun U Z => congrArg₂ (·-·) (third_swap P ht (g p) (D U) (D Z))
      (third_swap P ht (f p) (D U) (D Z))) hH X Y
  change metricCoefficient 3 ht a g p X Y-metricCoefficient 3 ht a f p X Y =
    third P ht (g p) (D X) (D Y)-third P ht (f p) (D X) (D Y) at e
  rw [←assembled_coefficient_form 3 ht a g hg,←assembled_coefficient_form 3 ht a f hf] at e
  simpa only [show (3:ℕ).factorial=6 by decide,Nat.cast_ofNat,third,g,withChi,
    LinearMap.smul_apply,smul_eq_mul,sub_mul] using e

end Petersen.MetricFamily
