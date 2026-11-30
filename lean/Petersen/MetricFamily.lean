import Petersen.Assembly
import Petersen.BackgroundMetric
import Petersen.Perturbation

/-! # The assembled perturbation, in tangent coordinates

The blocks in this file are determined by the point, parameter, amplitudes,
and the scalar Fourier corrections. Only the mixed and vertical blocks of
the prescribed polynomial are retained in the total metric.
-/

noncomputable section
namespace Petersen.MetricFamily

open Perturbation
open scoped Manifold Matrix

abbrev frame := sphereFrame

def prescribed {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Total → CorrectionValues)
    (s : ℝ) (p : Total) (X Y : TangentSpace totalModel p) : ℝ :=
  let point := Cheeger.ambientPoint p
  let v := Cheeger.ambientD p X
  let w := Cheeger.ambientD p Y
  Cheeger.totalPair ht p X Y + s * first point ht a v w +
    s^2 * second point ht a (f p) v w + s^3 * third point ht (f p) v w

def baseBlock (t : ℝ) (a : Amplitudes) (s : ℝ) (p : Sphere₂) : Block :=
  Matrix.of fun i j => base (Cheeger.point p) t a.c s
    (Cheeger.sphereDifferential p (frame i)) (Cheeger.sphereDifferential p (frame j))

def mixedBlock {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Total → CorrectionValues)
    (s : ℝ) (p : Total) : Block :=
  Matrix.of fun i j => prescribed ht a f s p (frame i, 0) (0, frame j)

def verticalBlock {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Total → CorrectionValues)
    (s : ℝ) (p : Total) : Block :=
  Matrix.of fun i j => prescribed ht a f s p (0, frame i) (0, frame j)

def assembled {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Total → CorrectionValues)
    (s : ℝ) (p : Total) (X Y : TangentSpace totalModel p) : ℝ :=
  let B := mixedBlock ht a f s p
  let C := verticalBlock ht a f s p
  Schur.blockForm (Schur.upperBlock (baseBlock t a s p.1) B C) B C
    (splitComponents X) (splitComponents Y)

theorem prescribed_zero {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Total → CorrectionValues)
    (p : Total) (X Y : TangentSpace totalModel p) :
    prescribed ht a f 0 p X Y = Cheeger.totalPair ht p X Y := by simp [prescribed]

theorem vertical_symmetric {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Total → CorrectionValues)
    (s : ℝ) (p : Total) : (verticalBlock ht a f s p).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  let P := Cheeger.ambientPoint p
  let W := fun k => Cheeger.ambientD p (0, frame k)
  change Background.metric P ht (W j) (W i) + s * first P ht a (W j) (W i) +
    s^2 * second P ht a (f p) (W j) (W i) + s^3 * third P ht (f p) (W j) (W i) = _
  rw [Background.metric_symmetric P ht (W j) (W i), first_swap P ht a (W j) (W i),
    second_swap P ht a (f p) (W j) (W i), third_swap P ht (f p) (W j) (W i)]
  rfl

/-- Every smooth realization of the prescribed blocks with positive symmetric
vertical part has exactly the first projection as a Riemannian submersion. -/
theorem projection {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Total → CorrectionValues)
    (s : ℝ) (g : TotalMetric) (b : BaseMetric)
    (hg : ∀ p X Y, g.inner p X Y = assembled ht a f s p X Y)
    (hb : ∀ p X Y, b.inner p X Y = Schur.pair (baseBlock t a s p) (components X) (components Y))
    (hpos : ∀ p, Schur.StrictlyPositive (verticalBlock ht a f s p)) :
    ProjectionSubmersion g b :=
  submersion_of_schur g b _ _ _ hb hg (vertical_symmetric ht a f s) hpos

end Petersen.MetricFamily
