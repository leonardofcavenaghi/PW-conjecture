import Petersen.MetricTaylorCoefficient

/-! # Dependence of the actual second metric coefficient on the scalar corrections -/

noncomputable section
namespace Petersen.MetricFamily
open Background Perturbation GaugeComparison Manifold Filter Topology Matrix
open scoped ContDiff Matrix

/-- Scalar correction functions enter the Schur-assembled metric at order
two through precisely the prescribed vertical tensors, on every pair of
tangent vectors. The quadratic horizontal Gram correction cancels. -/
theorem assembled_second_difference {t : ℝ} (ht : 0<t) (a : Amplitudes) {f g : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hg : SmoothCorrections g) (p : Petersen.Total) (X Y : E₄) :
    iteratedDeriv 2 (fun s=>assembled ht a f s p X Y) 0/2-
      iteratedDeriv 2 (fun s=>assembled ht a g s p X Y) 0/2=
      second (Cheeger.ambientPoint p) ht a (f p) (Cheeger.ambientD p X) (Cheeger.ambientD p Y)-
      second (Cheeger.ambientPoint p) ht a (g p) (Cheeger.ambientD p X) (Cheeger.ambientD p Y) := by
  let D := Cheeger.ambientD p
  let P := Cheeger.ambientPoint p
  let K := backgroundShift ht a f p
  let J := metricCoefficient 2 ht a f p-metricCoefficient 2 ht a g p
  let H := (second P ht a (f p)-second P ht a (g p)).comp D.toLinearMap D.toLinearMap
  have hv : verticalBlock ht a f 0 p=verticalBlock ht a g 0 p := by ext i j; simp [verticalBlock,prescribed_zero]
  have hm : mixedBlock ht a f 0 p=mixedBlock ht a g 0 p := by ext i j; simp [mixedBlock,prescribed_zero]
  have hK : backgroundShift ht a g p=K := by simp only [K,backgroundShift,hv,hm]
  have h₁ : coeff (adaptedMixedBlock ht a f p) 1=coeff (adaptedMixedBlock ht a g p) 1 := by
    ext i j
    have h (F : Petersen.Total → CorrectionValues) := adaptedMixed_coeff ht a F p i j (1:Fin 4)
    exact (h f).trans (by simpa only [hK] using (h g).symm)
  have hhor : coeff (horizontalBlock ht a f p) 2=coeff (horizontalBlock ht a g p) 2 := by
    rw [(assembled_horizontal_coefficients ht a f p).2.1,(assembled_horizontal_coefficients ht a g p).2.1,h₁]
    simp only [hv]
  have hh (i j : Fin 2) : J (graphFrame K i) (graphFrame K j)=H (graphFrame K i) (graphFrame K j) := by
    let e := graphFrame K
    let v (i : Fin 2) := Cheeger.sphereDifferential p.1 (sphereFrame i)
    have heq (i : Fin 2) : D (e i) = lift P t (v i) := (Cheeger.horizontal_graph ht p (e i)).1 (graphFrame_horizontal ht a f p i)
    have htang (i : Fin 2) : P.1 ⬝ᵥ v i = 0 := (Cheeger.ambientD_tangent p (e i)).1
    have hver (w : Vec) (i : Fin 2) : flat P ht (V P w) (lift P t (v i))=0 := by
      change metric P ht (V P w) (lift P t (v i))=0
      rw [metric_symmetric,lift_pair P ht (Cheeger.point_unit p.1) _ (htang i)]
      simp [V]
    have hj : metricCoefficient 2 ht a f p (e i) (e j)=metricCoefficient 2 ht a g p (e i) (e j) := by
      rw [←assembled_coefficient_form 2 ht a f hf,←assembled_coefficient_form 2 ht a g hg]
      have he:=congrArg (fun M : Block=>M i j) hhor
      simpa only [coeff,horizontalBlock,Matrix.of_apply,hK,Nat.factorial_two,Nat.cast_ofNat] using he
    change metricCoefficient 2 ht a f p (e i) (e j)-metricCoefficient 2 ht a g p (e i) (e j)=
      second P ht a (f p) (D (e i)) (D (e j))-second P ht a (g p) (D (e i)) (D (e j))
    rw [hj,heq,heq]
    simp [second,sym_apply,hver]
  have ef := assembled_coefficient_form 2 ht a f hf p X Y
  have eg := assembled_coefficient_form 2 ht a g hg p X Y
  simp only [Nat.factorial_two,Nat.cast_ofNat] at ef eg
  rw [ef,eg]
  apply paired_frame_ext K J H _ _ _ hh X Y
  · intro U z
    exact congrArg₂ (·-·) (metricCoefficient_vertical 2 ht a f hf p U z) (metricCoefficient_vertical 2 ht a g hg p U z)
  · intro U V
    exact congrArg₂ (·-·) (metricCoefficient_symm 2 ht a f hf p U V) (metricCoefficient_symm 2 ht a g hg p U V)
  · intro U V
    exact congrArg₂ (·-·) (second_swap P ht a (f p) (D U) (D V)) (second_swap P ht a (g p) (D U) (D V))

end Petersen.MetricFamily
