import Petersen.CorrectedDiagonalMinimum
import Petersen.TiltedForcingRealization

/-! # The finite effect of both mixed scalar corrections on the actual reduced quadratic -/

noncomputable section
open Filter Topology Manifold
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularVariation AngularChart FlatCoordinates Background Perturbation MetricFamily
local notation "T" => Background.Total

/-- Add two global scalar corrections in the A,d and B,d channels of (14). -/
def addMixed (f : Petersen.Total → CorrectionValues) (u v : Petersen.Total → ℝ) (p : Petersen.Total) : CorrectionValues :=
  { f p with ad := (f p).ad+u p, bd := (f p).bd+v p }

theorem smooth_addMixed {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    {u v : Petersen.Total → ℝ} (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v) :
    SmoothCorrections (addMixed f u v) :=
  ⟨hf.faa,hf.fbb,hf.fab,hf.ad.add hu,hf.bd.add hv,hf.chi⟩

def mixedWeight (a : Amplitudes) (b : Vec) (u v : ℝ) :=
  2*a.A*a.d*(ex ⬝ᵥ b)*(ez ⬝ᵥ b)*u + 2*a.B*a.d*(ey ⬝ᵥ b)*(ez ⬝ᵥ b)*v

def mixedScalar {P : T} {b : Vec} (hp : Equatorial P b) (a : Amplitudes) (u v : Petersen.Total → ℝ) (r : Angle) :=
  let p:=sphereParam hp (angleInclude r)
  mixedWeight a b (u p) (v p)

theorem mixedScalar_smooth {P : T} {b : Vec} (hp : Equatorial P b) (a : Amplitudes) {u v : Petersen.Total → ℝ}
    (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v) : ContDiff ℝ ∞ (mixedScalar hp a u v) := by
  have hr := (sphereParam_smooth hp).comp angleInclude.contDiff.contMDiff
  exact (contDiff_const.mul (contMDiff_iff_contDiff.mp (hu.comp hr))).add (contDiff_const.mul (contMDiff_iff_contDiff.mp (hv.comp hr)))

private theorem correction_pair {P : T} (ht : 0< t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (u v : Petersen.Total → ℝ) (p : Petersen.Total) (U W : T) :
    second P ht a (addMixed f u v p) U W-second P ht a (f p) U W=
    2*a.A*a.d*u p*sym (flat P ht (V P ex)) (flat P ht (V P ez)) U W+
    2*a.B*a.d*v p*sym (flat P ht (V P ey)) (flat P ht (V P ez)) U W := by
  simp [second,addMixed]; ring

/-- The scalar corrections change the normalized true minimizing quadratic by the
single angular Fourier operator with the two normal-axis weights. The identity is
exact at every tilt and for unrestricted amplitudes. -/
theorem mixed_minimum_difference {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (hgen : (P.1 ⬝ᵥ P.2)^2<1) {a : Amplitudes} {f : Petersen.Total → CorrectionValues}
    {u v : Petersen.Total → ℝ} {G H : Family}
    (hG : ChartRealizes hp ht a (addMixed f u v) G) (hH : ChartRealizes hp ht a f H)
    (hf : SmoothCorrections f) (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v)
    (hsmG : ContDiff ℝ ∞ G) (hsmH : ContDiff ℝ ∞ H) {r : ℝ} (hr : 0<r) :
    iteratedDeriv 2 (longitudeMinimum G r) 0/2-iteratedDeriv 2 (longitudeMinimum H r) 0/2=
      Fourier.realCorrection t (mixedScalar hp a u v) 0 := by
  have hf' := smooth_addMixed hf hu hv
  have hf₁ : slice (timeD G) 0=slice (timeD H) 0 := by
    funext x U V
    exact sub_eq_zero.mp (hG.first_difference hH hf' hf hsmG hsmH x U V)
  rw [longitude_minimum_compare hp ht hgen hsmG hsmH hG.background hH.background hf₁ hr]
  let D (U V : Angle) := angularCoefficient G 0 angleInclude U V-angularCoefficient H 0 angleInclude U V
  let F := mixedScalar hp a u v
  have hvals (q : Angle) : D X X q=F q/(4*(1+2*t)^2) ∧ D Y Y q=F q/4 ∧ D X Y q=F q/(4*(1+2*t)) := by
    let p:=sphereParam hp (angleInclude q)
    let Q:=torusPoint P b q
    have hQ : Equatorial Q b := equatorial_param hp (angleVector q)
    obtain ⟨hx,hy,hz⟩ := vertical_entries hQ ht ex ez
    obtain ⟨hx',hy',hz'⟩ := vertical_entries hQ ht ey ez
    have hentries (U W : Angle) := (hG.angular_difference hH hf' hf hsmG hsmH q U W).trans (correction_pair ht a f u v p _ _)
    have hX := hentries X X
    have hY := hentries Y Y
    have hZ := hentries X Y
    change D X X q=_ at hX
    change D Y Y q=_ at hY
    change D X Y q=_ at hZ
    rw [hX,hY,hZ]
    change _*(sym _ _ (frameX Q b) (frameX Q b))+_*(sym _ _ (frameX Q b) (frameX Q b))=_ ∧
      _*(sym _ _ (frameY Q b) (frameY Q b))+_*(sym _ _ (frameY Q b) (frameY Q b))=_ ∧
      _*(sym _ _ (frameX Q b) (frameY Q b))+_*(sym _ _ (frameX Q b) (frameY Q b))=_
    rw [hx,hx',hy,hy',hz,hz']
    dsimp only [F,mixedScalar,mixedWeight,p]
    refine ⟨?_,?_,?_⟩ <;> field_simp [show 1+2*t≠0 by linarith] <;> ring
  have hx : D X X=(1/(4*(1+2*t)^2)) • F := funext fun q=>by simpa only [Pi.smul_apply,smul_eq_mul,one_div,div_eq_inv_mul,mul_one] using (hvals q).1
  have hy : D Y Y=((1:ℝ)/4) • F := funext fun q=>by simpa only [Pi.smul_apply,smul_eq_mul,one_div,div_eq_inv_mul,mul_one] using (hvals q).2.1
  have hz : D X Y=(1/(4*(1+2*t))) • F := funext fun q=>by simpa only [Pi.smul_apply,smul_eq_mul,one_div,div_eq_inv_mul,mul_one] using (hvals q).2.2
  change operator (D X X) (D Y Y) (D X Y) 0=_
  rw [hx,hy,hz,vertical_operator ht 1 F ((mixedScalar_smooth hp a hu hv).of_le (by decide)),one_mul]

end Petersen.GaugeComparison

namespace Petersen.MixedHalfTurn
open AngularVariation AngularChart GaugeComparison MetricFamily Perturbation

theorem tiltedQuadratic_addMixed {t : ℝ} (ht : 0<t) (a : AmplitudeSpace) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) {u v : Petersen.Total → ℝ} (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u)
    (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v) (q z : Angle) (hz : genericPhase z) :
    tiltedQuadratic ht a (smooth_addMixed hf hu hv) q z-tiltedQuadratic ht a hf q z=
      Fourier.realCorrection t (mixedScalar (equatorial q z) (amplitudes a) u v) 0 := by
  have hf' := smooth_addMixed hf hu hv
  obtain ⟨G,hg,hG⟩ := exists_angular_realization (equatorial q z) ht (amplitudes a) hf'
  obtain ⟨H,hh,hH⟩ := exists_angular_realization (equatorial q z) ht (amplitudes a) hf
  rw [tiltedQuadratic_actual ht a hf' q z hz (r:=1) zero_lt_one,tiltedQuadratic_actual ht a hf q z hz (r:=1) zero_lt_one,
    (actualMinimum_realizes ht hf' 1 q z hG).iteratedDeriv_eq 2,(actualMinimum_realizes ht hf 1 q z hH).iteratedDeriv_eq 2]
  exact mixed_minimum_difference (equatorial q z) ht (points_generic q z hz) hG hH hf hu hv hg hh zero_lt_one

end Petersen.MixedHalfTurn
