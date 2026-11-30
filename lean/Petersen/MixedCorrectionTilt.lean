import Petersen.MixedCorrectionEffect
import Petersen.EquatorialCorrection
import Petersen.CDTiltFamily

/-! # The first normal derivative of the mixed correction to reduced curvature -/

noncomputable section
open Filter Topology Manifold Matrix
open scoped ContDiff Matrix
namespace Petersen.MixedHalfTurn
open Background Perturbation AngularChart AngularVariation GaugeComparison MetricFamily TorusExtension
local notation "Z" => Angle × Angle
set_option maxHeartbeats 1000000

/-- Angular restriction of a global scalar field to the geodesic torus at a tilted flag. -/
def tiltRestriction (u : Petersen.Total → ℝ) (q z x : Angle) := u (sphereParam (equatorial q z) (angleInclude x))

theorem tiltRestriction_joint {u : Petersen.Total → ℝ} (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) :
    ContDiff ℝ ∞ (fun y : Z × Angle => tiltRestriction u y.1.1 y.1.2 y.2) := by
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  let Q (y : Z × Angle) := sphereParam (equatorial y.1.1 y.1.2) (angleInclude y.2)
  have hp := cartesian_param_smooth (tilted_points_smooth (contDiff_fst.fst (n:=∞)) contDiff_fst.snd)
    (axis_smooth.comp contDiff_fst.fst) (angleInclude.contDiff.comp contDiff_snd)
  have h₁ := Cheeger.coords.symm.toContinuousLinearMap.contMDiff.comp hp.fst.contMDiff
  have h₂ := Cheeger.coords.symm.toContinuousLinearMap.contMDiff.comp hp.snd.contMDiff
  have hQ : ContMDiff 𝓘(ℝ,Z × Angle) totalModel ∞ Q :=
    ((h₁.codRestrict_sphere (n:=2) fun y => (Q y).1.property).prodMk
      (h₂.codRestrict_sphere (n:=2) fun y => (Q y).2.property))
  exact contMDiff_iff_contDiff.mp (hu.comp hQ)

private theorem tiltRestriction_spatial {u : Petersen.Total → ℝ} (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) (q z : Angle) :
    ContDiff ℝ ∞ (tiltRestriction u q z) :=
  contMDiff_iff_contDiff.mp (hu.comp ((sphereParam_smooth (equatorial q z)).comp angleInclude.contDiff.contMDiff))

def tiltCorrection (t : ℝ) (u : Petersen.Total → ℝ) (q z : Angle) := Fourier.realCorrection t (tiltRestriction u q z) 0

private theorem parameter_correction_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) {K : E × Angle → ℝ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (fun y : E => Fourier.realCorrection t (fun x => K (y,x)) 0) := by
  let L : Angle →L[ℝ] E × Angle := ContinuousLinearMap.inr ℝ E Angle
  let w : E×Angle := L (1+t,t)
  have H (y : E) : Fourier.realCorrection t (fun x => K (y,x)) 0=
      -(2*(1+2*t)^2)⁻¹ * fderiv ℝ (fderiv ℝ K) (y,0) w w := by
    let F := fun z : E×Angle => K ((y,0)+z)
    have hF : ContDiff ℝ 2 F := hK.of_le (by decide) |>.comp (contDiff_const.add contDiff_id)
    have he : (fun x => K (y,x))= F ∘ L := by funext x; simp [F,L]
    rw [he,Fourier.realCorrection,L.iteratedFDeriv_comp_right hF _ (by simp),map_zero]
    dsimp only [F]
    rw [iteratedFDeriv_comp_add_left,add_zero,ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_two_apply]
  simp_rw [H]
  have hD := ((hK.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).comp
    ((contDiff_id (E:=E)).prodMk (contDiff_const (c:=(0:Angle))))
  exact contDiff_const.mul ((hD.clm_apply (contDiff_const (c:=w))).clm_apply (contDiff_const (c:=w)))

theorem tiltCorrection_smooth (t : ℝ) {u : Petersen.Total → ℝ} (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) :
    ContDiff ℝ ∞ (fun y : Z => tiltCorrection t u y.1 y.2) := parameter_correction_smooth (E:=Z) (K:=fun y : Z×Angle=>tiltRestriction u y.1.1 y.1.2 y.2) t (tiltRestriction_joint hu)

/-- At the north axis the angular operator is precisely the physical longitude operator. -/
theorem tiltCorrection_zero (t : ℝ) {u : Petersen.Total → ℝ} (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u) (z : Angle) :
    tiltCorrection t u 0 z=Fourier.realCorrection t (u ∘ equatorPoint) z := by
  have center (v : Angle) : points 0 v = Cheeger.ambientPoint (equatorPoint v) := by
    rw [equatorPoint_ambient]
    ext i <;> fin_cases i <;> simp [points,circle,ex,ez,crossProduct,Matrix.cons_val_two]
  have e (v x : Angle) : sphereParam (equatorial 0 v) (angleInclude x)=equatorPoint (v+x) := by
    simpa using chart_equator (equatorial 0 v) v (center v) (ε:=1) (Or.inl rfl) (by simp) x
  have H : tiltRestriction u 0 z=fun x => (u ∘ equatorPoint) (z+(1:ℝ) • x) := by funext x; simpa only [Function.comp_apply,one_smul,zero_add] using congrArg u (e z x)
  have hs := tiltRestriction_spatial hu 0 0
  have he : tiltRestriction u 0 0=u ∘ equatorPoint := by funext x; simpa only [Function.comp_apply,zero_add] using congrArg u (e 0 x)
  have hss : ContDiff ℝ ∞ (tiltRestriction u 0 0) := hs
  rw [he] at hss
  unfold tiltCorrection
  rw [H]
  exact correction_equator_chart t (u ∘ equatorPoint) (hss.of_le (by decide)) z (ε:=1) (Or.inl rfl)

private theorem correction_linear (t l m : ℝ) {f g : Angle → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Fourier.realCorrection t (fun x=>l*f x+m*g x) 0=l*Fourier.realCorrection t f 0 + m*Fourier.realCorrection t g 0 := by
  have hF := ((hf.const_smul l).of_le (by decide) : ContDiff ℝ 2 (l • f))
  have hG := ((hg.const_smul m).of_le (by decide) : ContDiff ℝ 2 (m • g))
  change Fourier.realCorrection t (l • f + m • g) 0=_
  unfold Fourier.realCorrection
  rw [iteratedFDeriv_add_apply (f:=l • f) (g:=m • g) (x:=0) hF.contDiffAt hG.contDiffAt]
  simp only [
    iteratedFDeriv_const_smul_apply (hf.of_le (by decide) : ContDiff ℝ 2 f).contDiffAt,
    iteratedFDeriv_const_smul_apply (hg.of_le (by decide) : ContDiff ℝ 2 g).contDiffAt,
    ContinuousMultilinearMap.add_apply,ContinuousMultilinearMap.smul_apply,smul_eq_mul]
  ring

/-- The exact formula holds also at exceptional phases by smoothness of the physical minimum. -/
theorem tiltedQuadratic_addMixed_all {t : ℝ} (ht : 0<t) (a : AmplitudeSpace) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) {u v : Petersen.Total → ℝ} (hu : ContMDiff totalModel 𝓘(ℝ) ∞ u)
    (hv : ContMDiff totalModel 𝓘(ℝ) ∞ v) (q z : Angle) :
    tiltedQuadratic ht a (smooth_addMixed hf hu hv) q z - tiltedQuadratic ht a hf q z =
      mixedWeight (amplitudes a) (axis q) (tiltCorrection t u q z) (tiltCorrection t v q z) := by
  let hf' := smooth_addMixed hf hu hv
  let e : Angle → Z := fun x=>(q,x)
  have he : ContDiff ℝ ∞ e := contDiff_const.prodMk contDiff_id
  apply dense_genericPhase.induction (P:=fun z=>tiltedQuadratic ht a hf' q z-tiltedQuadratic ht a hf q z =
    mixedWeight (amplitudes a) (axis q) (tiltCorrection t u q z) (tiltCorrection t v q z)) _ _ z
  · intro x hx
    rw [tiltedQuadratic_addMixed ht a hf hu hv q x hx]
    have h (U : Petersen.Total → ℝ) (hU : ContMDiff totalModel 𝓘(ℝ) ∞ U) : ContDiff ℝ ∞ (tiltRestriction U q x) :=
      tiltRestriction_spatial hU q x
    exact correction_linear t _ _ (h u hu) (h v hv)
  · exact isClosed_eq (((tiltedQuadratic_smooth ht a hf').comp he).sub ((tiltedQuadratic_smooth ht a hf).comp he)).continuous
      ((continuous_const.mul ((tiltCorrection_smooth t hu).comp he).continuous).add (continuous_const.mul ((tiltCorrection_smooth t hv).comp he).continuous))

end Petersen.MixedHalfTurn
