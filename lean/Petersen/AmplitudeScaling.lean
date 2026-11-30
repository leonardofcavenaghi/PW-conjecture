import Petersen.SmoothDeformation

/-! # Exact amplitude scaling before the cubic correction in Section 8 -/

noncomputable section
namespace Petersen.MetricFamily
open Perturbation Matrix
open scoped Matrix

abbrev AmplitudeSpace := Fin 4 → ℝ

/-- The order of coordinates is A, B, c, d as in (13)–(15). -/
def amplitudes (v : AmplitudeSpace) : Amplitudes := ⟨v 0,v 1,v 2,v 3⟩

theorem first_amplitude_smul (p : Background.Total) {t : ℝ} (ht : 0<t) (v : AmplitudeSpace)
    (r : ℝ) (X Y : Background.Total) :
    first p ht (amplitudes (r • v)) X Y = r * first p ht (amplitudes v) X Y := by
  simp [first,amplitudes]; ring

theorem second_amplitude_smul (p : Background.Total) {t : ℝ} (ht : 0<t) (v : AmplitudeSpace)
    (r : ℝ) (f : CorrectionValues) (X Y : Background.Total) :
    second p ht (amplitudes (r • v)) f X Y = r^2 * second p ht (amplitudes v) f X Y := by
  simp [second,amplitudes]; ring

/-- Before the third-order correction, moving in the direction v in
amplitude space gives exactly the original one-parameter Schur family. -/
theorem assembled_amplitude_smul {t : ℝ} (ht : 0<t) (v : AmplitudeSpace)
    {f : Total → CorrectionValues} (hf : ∀ p, (f p).chi=0) (r q : ℝ) (p : Total) (X Y : E₄) :
    assembled ht (amplitudes (r • v)) f q p X Y = assembled ht (amplitudes v) f (q*r) p X Y := by
  have he (x y : E₄) : prescribed ht (amplitudes (r • v)) f q p x y =
      prescribed ht (amplitudes v) f (q*r) p x y := by
    simp only [prescribed,first_amplitude_smul,second_amplitude_smul,third,hf,zero_smul,LinearMap.zero_apply,mul_zero,add_zero]
    ring
  have hb : baseBlock t (amplitudes (r • v)) q p.1 = baseBlock t (amplitudes v) (q*r) p.1 := by
    ext i j
    simp only [baseBlock,Matrix.of_apply,amplitudes,Pi.smul_apply,smul_eq_mul,base]
    ring
  have hm : mixedBlock ht (amplitudes (r • v)) f q p = mixedBlock ht (amplitudes v) f (q*r) p :=
    Matrix.ext fun i j => he _ _
  have hv : verticalBlock ht (amplitudes (r • v)) f q p = verticalBlock ht (amplitudes v) f (q*r) p :=
    Matrix.ext fun i j => he _ _
  simp only [assembled,hb,hm,hv]

end Petersen.MetricFamily
