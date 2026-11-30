import Petersen.PureCQuadratic
import Petersen.TorusCubicPolarization

/-! # Polarization of the actual reduced quadratic on physical plane tilts -/

noncomputable section
namespace Petersen.MixedHalfTurn
open Perturbation MetricFamily CompactPlanes AngularVariation AngularChart Background GaugeComparison Filter Topology
open scoped ContDiff Matrix

/-- At each tilted flag a single bilinear form gives the same quadratic
coefficient for every amplitude ray. -/
theorem tilted_bilinear {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (hχ : ∀ p,(f p).chi=0) (q z : Angle) :
    ∃ T : AmplitudeSpace →ₗ[ℝ] AmplitudeSpace →ₗ[ℝ] ℝ, ∀ v, tiltedQuadratic ht v hf q z=T v v := by
  obtain ⟨H,he⟩ := flagJet_multilinear ht hf hχ (tiltedAxes q z).rotation (Real.cos_sq_add_sin_sq (z.2-z.1)) 2
  let L := (MultilinearMap.ofSubsingleton ℝ AmplitudeSpace _ (0 : Fin 1)).symm H.toMultilinearMap.curryRight
  have eqn (v : AmplitudeSpace) : L v v=H (fun _ => v) := by
    change H (Fin.snoc (fun _ : Fin 1 => v) v)=_
    congr 1
    ext i; fin_cases i <;> rfl
  refine ⟨(1/(1+2*t)/2) • L,fun v => ?_⟩
  simp only [tiltedQuadratic,he,LinearMap.smul_apply,smul_eq_mul,eqn]
  ring

def crossAC {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (A B : ℝ) (q z : Angle) :=
  (tiltedQuadratic ht ![A,B,1,0] hf q z-tiltedQuadratic ht ![-A,-B,1,0] hf q z)/2

def crossCD {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (q z : Angle) :=
  (tiltedQuadratic ht ![0,0,1,1] hf q z-tiltedQuadratic ht ![0,0,1,-1] hf q z)/2

/-- The five non-diagonal terms and their exact factors in the full reduced quadratic. -/
theorem tilted_quadratic_expansion {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (hχ : ∀ p,(f p).chi=0) (A B c d : ℝ) (q z : Angle) :
    tiltedQuadratic ht ![A,B,c,d] hf q z=tiltedQuadratic ht ![A,B,0,0] hf q z+
      c*crossAC ht hf A B q z+2*d*physicalMixed ht hf A B (q,z)+
      c^2*tiltedQuadratic ht ![0,0,1,0] hf q z+c*d*crossCD ht hf q z+d^2*tiltedQuadratic ht ![0,0,0,1] hf q z := by
  obtain ⟨T,hT⟩ := tilted_bilinear ht hf hχ q z
  let Q (a b j k : ℝ) := tiltedQuadratic ht ![a,b,j,k] hf q z
  let U : AmplitudeSpace := ![A,B,0,0]
  let V : AmplitudeSpace := ![0,0,1,0]
  let W : AmplitudeSpace := ![0,0,0,1]
  have H (i j k : ℝ) : Q (i*A) (i*B) j k=T (i • U+j • V+k • W) (i • U+j • V+k • W) := by
    have hv : ![i*A,i*B,j,k]=i • U+j • V+k • W := by
      ext n; fin_cases n <;> simp [U,V,W,Matrix.cons_val_two,Matrix.cons_val_three]
    exact (hT _).trans (congrArg (fun a => T a a) hv)
  have h₁ (j k : ℝ) : Q A B j k=T (U+j • V+k • W) (U+j • V+k • W) := by simpa only [one_mul,one_smul] using H 1 j k
  have h₀ (j k : ℝ) : Q 0 0 j k=T (j • V+k • W) (j • V+k • W) := by simpa only [zero_mul,zero_smul,zero_add] using H 0 j k
  have hneg (j k : ℝ) : Q (-A) (-B) j k=T (-U+j • V+k • W) (-U+j • V+k • W) := by simpa only [neg_one_mul,neg_one_smul] using H (-1) j k
  change Q A B c d=Q A B 0 0+c*((Q A B 1 0-Q (-A) (-B) 1 0)/2)+
    2*d*((Q (1*A) (1*B) 0 1-Q (-1*A) (-1*B) 0 1-Q (1*A) (1*B) 0 (-1)+Q (-1*A) (-1*B) 0 (-1))/8)+
    c^2*Q 0 0 1 0+c*d*((Q 0 0 1 1-Q 0 0 1 (-1))/2)+d^2*Q 0 0 0 1
  simp only [one_mul,neg_one_mul,h₁,hneg,h₀,map_add,map_smul,map_neg,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.neg_apply,smul_eq_mul]
  ring

end Petersen.MixedHalfTurn
