import Petersen.CertificateCovectorRay
import Petersen.Perturbation

/-! # The prescribed quadratic tensor on both pure-axis test slices -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix Perturbation

def Axis.direction (ax : Axis) : Background.Vec := match ax with
  | .x => ex
  | .y => ey

/-- Formula (25) on the two rotated coordinate slices, evaluated with the
Cheeger metric at the actual spatial point. -/
def pureSecond (P X Y : Background.Total) (w : Background.Vec) :=
  let g := Background.metric P (t:=1) (by norm_num)
  let K := Background.rotation P
  let V := Perturbation.V P ez
  g (K ez) (K ez)*g X (K ez)*g Y (K ez) +
    g (K w) (K w)*(1/4)*g X V*g Y V +
    g (K ez) (K w)*(1/2)*(g X (K ez)*g Y V+g Y (K ez)*g X V)

def raySecond (ax : Axis) (c s : ℝ) (d : Vec) (i j : Fin 4) (t : ℝ) :=
  pureSecond (rayPoint c s d t) (rayColumn c s d t i) (rayColumn c s d t j) ax.direction

def pureAmplitudes : Perturbation.Amplitudes := ⟨0,0,1,1⟩

/-- In the original axis orientation this tensor is exactly the quadratic
coefficient of the prescribed global polynomial for (A,B,c,d)=(0,0,1,1). -/
theorem pureSecond_global (P X Y : Background.Total) (f : CorrectionValues) :
    pureSecond P X Y ex = Perturbation.second P (t:=1) (by norm_num) pureAmplitudes f X Y := by
  simp [pureSecond, Perturbation.second, pureAmplitudes, sym_apply, flat,
    Background.metric_symmetric P (t:=1) (by norm_num) X,
    Background.metric_symmetric P (t:=1) (by norm_num) Y, smul_eq_mul]
  ring

theorem prescribedAxis_correct {c s : ℝ} (hc : c^2+s^2=1) (ax : Axis) (d : Vec) (i j : Fin 4) :
    HasJet (raySecond ax c s d i j) (prescribedAxis ax c s d i j) := by
  let z := ez
  let w := ax.direction
  let Z := fun n => scalar (z n)
  let W := fun n => scalar (w n)
  have hz := constantVectorJet z
  have hw := constantVectorJet w
  have hzz := rotationPairJet_correct hc d hz hz
  have hww := rotationPairJet_correct hc d hw hw
  have hzw := rotationPairJet_correct hc d hz hw
  have hki := killingJet_correct hc d hz i
  have hkj := killingJet_correct hc d hz j
  have hvi := verticalCovectorJet_correct hc d hz i
  have hvj := verticalCovectorJet_correct hc d hz j
  have ht := (((hzz.mul hki).mul hkj).add ((((hww.mul (HasJet.const (1/4))).mul hvi).mul hvj))).add
    ((hzw.mul (HasJet.const (1/2))).mul ((hki.mul hvj).add (hkj.mul hvi)))
  convert ht using 1
  cases ax <;> rfl

end Petersen.Certificate.BackgroundJets
