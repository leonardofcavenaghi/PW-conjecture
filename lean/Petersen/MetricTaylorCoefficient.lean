import Petersen.AssembledFirstVariation

/-! # Taylor coefficients of the actual Schur metric as bilinear forms -/

noncomputable section
namespace Petersen.MetricFamily
open Background Perturbation GaugeComparison Manifold Filter Topology Matrix
open scoped ContDiff Matrix
local notation "T" => Background.Total
local notation "AmbientForm" => T →L[ℝ] T →L[ℝ] ℝ

private theorem eval_order (n : ℕ) (F : ℝ → AmbientForm) (hf : ContDiffAt ℝ ∞ F 0) (U V : T) :
    iteratedDeriv n (fun s=>F s U V) 0 = iteratedDeriv n F 0 U V := by
  let L : AmbientForm →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ V).comp (ContinuousLinearMap.apply ℝ (T →L[ℝ] ℝ) U)
  change iteratedDeriv n (L ∘ F) 0=L (iteratedDeriv n F 0)
  simp only [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_left hf (WithTop.coe_le_coe.mpr (le_top (a:=(n:ℕ∞))))]
  rfl

def metricCoefficient (n : ℕ) {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (p : Petersen.Total) : LinearMap.BilinForm ℝ E₄ :=
  let D : E₄ →L[ℝ] T := Cheeger.ambientD p
  (1/(n.factorial:ℝ)) • ((iteratedDeriv n (fun s=>fullForm ht a f s p) 0).bilinearComp D D).toLinearMap₁₂

theorem assembled_coefficient_form (n : ℕ) {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (hf : SmoothCorrections f) (p : Petersen.Total) (X Y : E₄) :
    iteratedDeriv n (fun s=>assembled ht a f s p X Y) 0/(n.factorial:ℝ)=metricCoefficient n ht a f p X Y := by
  let F (q : ℝ) := fullForm ht a f q p
  have hdet := (eventually_vert_positive ht a hf).self_of_nhds p
  have hsm : ContDiffAt ℝ ∞ F 0 := contMDiffAt_iff_contDiffAt.mp
    (fullForm_smoothAt ht a f hf (contDiff_id.contMDiff) contMDiff_const (0:ℝ) hdet.isUnit_det.ne_zero)
  have he : (fun s=>assembled ht a f s p X Y) =ᶠ[𝓝 0] fun s=>F s (Cheeger.ambientD p X) (Cheeger.ambientD p Y) := by
    filter_upwards [eventually_vert_positive ht a hf] with s hs
    exact (smoothTotal_assembled ht a f s hf hs p X Y).symm
  rw [he.iteratedDeriv_eq n,eval_order n F hsm]
  change _/(n.factorial:ℝ)=(1/(n.factorial:ℝ))*(iteratedDeriv n F 0 (Cheeger.ambientD p X) (Cheeger.ambientD p Y))
  ring

theorem metricCoefficient_symm (n : ℕ) {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (hf : SmoothCorrections f) (p : Petersen.Total) (X Y : E₄) :
    metricCoefficient n ht a f p X Y=metricCoefficient n ht a f p Y X := by
  rw [← assembled_coefficient_form n ht a f hf,← assembled_coefficient_form n ht a f hf]
  have he : (fun s=>assembled ht a f s p X Y) =ᶠ[𝓝 0] fun s=>assembled ht a f s p Y X := by
    filter_upwards [eventually_vert_positive ht a hf] with s hs
    rw [←smoothTotal_assembled ht a f s hf hs,←smoothTotal_assembled ht a f s hf hs]
    exact (smoothTotal ht a f s hf hs).symm p X Y
  rw [he.iteratedDeriv_eq n]

theorem metricCoefficient_vertical (n : Fin 4) {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (hf : SmoothCorrections f) (p : Petersen.Total) (X : E₄) (v : E₂) :
    metricCoefficient n ht a f p X (0,v)=
      let P := Cheeger.ambientPoint p
      let U := Cheeger.ambientD p X
      let W := Cheeger.ambientD p (0,v)
      ![Cheeger.totalPair ht p X (0,v),first P ht a U W,second P ht a (f p) U W,third P ht (f p) U W] n := by
  rw [←assembled_coefficient_form n ht a f hf]
  have he : (fun s=>assembled ht a f s p X (0,v)) =ᶠ[𝓝 0] (fun s=>prescribed ht a f s p X (0,v)) := by
    filter_upwards [eventually_vert_positive ht a hf] with s hs
    rw [←smoothTotal_assembled ht a f s hf hs,vertical_agree,givenForm_spec]
  rw [he.iteratedDeriv_eq n]
  exact polynomial_coeff _ _ _ _ n

end Petersen.MetricFamily
