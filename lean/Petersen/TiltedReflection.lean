import Petersen.FullEquatorReflection
import Petersen.TiltedForcingRealization

/-! # Joint tilt reversal at fixed physical longitudes in the actual minimizing metric -/

noncomputable section
namespace Petersen.MixedHalfTurn
open Background Reflection Perturbation AngularChart AngularVariation FlatCoordinates MetricFamily GaugeComparison
open Topology Filter Set Metric
open scoped Matrix ContDiff
set_option maxHeartbeats 3500000

private theorem reflected_circle (p b : Vec) (u : ℝ) :
    circle (reflect ez p) (-reflect ez b) u=reflect ez (circle p b u) := by
  have hu : ez ⬝ᵥ ez=1 := by norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  simp only [circle,map_add,map_smul,map_neg,LinearMap.neg_apply,cross_reflect hu,neg_neg]

private theorem points_equator_reflect (q v : Angle) : points (-q) v=both ez (points q v) := by
  have he : east (-q)=reflect ez (east q) := by rw [east_neg,turn_apply,neg_neg]
  have ha : axis (-q)= -reflect ez (axis q) := axis_neg q
  exact Prod.ext (by simp only [points,he,ha,reflected_circle]; rfl) (by simp only [points,he,ha,reflected_circle]; rfl)

private theorem reflect_param (q v : Angle) (x : E₄) :
    param (points (-q) v) (axis (-q)) (reflectionEquiv x)=both ez (param (points q v) (axis q) x) := by
  have H (p b : Vec) (θ l : ℝ) :
      sphereVector (reflect ez p) (-reflect ez b) θ (-l)=reflect ez (sphereVector p b θ l) := by
    simp [sphereVector,reflected_circle]
  rw [points_equator_reflect,axis_neg]
  exact Prod.ext (H _ _ _ _) (H _ _ _ _)

private theorem reflect_param_deriv (q v : Angle) (x u : E₄) :
    fderiv ℝ (param (points (-q) v) (axis (-q))) (reflectionEquiv x) (reflectionEquiv u) =
    both ez (fderiv ℝ (param (points q v) (axis q)) x u) := by
  let R := (both ez).toContinuousLinearMap
  let F := param (points (-q) v) (axis (-q))
  let H := param (points q v) (axis q)
  have e : F ∘ reflectionEquiv= R ∘ H := funext (reflect_param q v)
  have he := congrArg (fun f : E₄ → Background.Total => fderiv ℝ f x u) e
  have hF : DifferentiableAt ℝ F (reflectionEquiv x) := (param_smooth _ _).differentiable (by simp) _
  have hH : DifferentiableAt ℝ H x := (param_smooth _ _).differentiable (by simp) _
  simpa only [fderiv_comp x hF reflectionEquiv.differentiableAt,reflectionEquiv.fderiv,
    fderiv_comp x R.differentiableAt hH,R.fderiv,ContinuousLinearMap.comp_apply] using he

private theorem reflect_field {t : ℝ} (ht : 0<t) (a : Amplitudes) {f : Petersen.Total → CorrectionValues}
    (hf : ReflectionInvariant f) (s : ℝ) (q v : Angle) :
    ChartCurvature.pull reflectionEquiv (actualField ht a f s _ _ (equatorial (-q) v)) =
      tensor (actualField ht (reverseD a) f s _ _ (equatorial q v)) := by
  funext x U W
  have hp : Cheeger.ambientPoint (sphereParam (equatorial (-q) v) (reflectionEquiv x))=
      both ez (Cheeger.ambientPoint (sphereParam (equatorial q v) x)) := by
    simp only [sphereParam_ambient,reflect_param]
  simp only [ChartCurvature.pull,reflectionEquiv.fderiv,actualField,tensor,ContinuousLinearMap.bilinearComp_apply]
  change fullForm ht a f s _ (fderiv ℝ (param (points (-q) v) (axis (-q))) (reflectionEquiv x) (reflectionEquiv U))
    (fderiv ℝ (param (points (-q) v) (axis (-q))) (reflectionEquiv x) (reflectionEquiv W))=_
  rw [reflect_param_deriv,reflect_param_deriv]
  exact fullForm_equator_reflect ht a hf s hp _ _

/-- Reflection sends the entire graph ball at tilt q to the graph ball
at tilt −q, preserving both phase coordinates and reversing only d. -/
theorem actualMinimum_equator_reflect {t : ℝ} (ht : 0<t) (a : Amplitudes) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hi : ReflectionInvariant f) (r : ℝ) (q v : Angle) :
    actualMinimum ht a f r (-q) v =ᶠ[𝓝 0] actualMinimum ht (reverseD a) f r q v := by
  let G := fun s => actualField ht a f s _ _ (equatorial (-q) v)
  let H := fun s => actualField ht (reverseD a) f s _ _ (equatorial q v)
  obtain ⟨J,hJ,hj⟩ := exists_angular_realization (equatorial (-q) v) ht a hf
  filter_upwards [actualMinimum_chart (equatorial (-q) v) ht hf hj] with s hs
  have he : G s=fun x => J (s,x) := by
    funext x
    apply ContinuousLinearMap.ext
    intro U
    apply ContinuousLinearMap.ext
    intro W
    exact congrFun (congrFun (congrFun hs x) U) W
  have hd : DifferentiableAt ℝ (G s) 0 := by
    rw [he]; exact (hJ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0
  let K (L : MetricField) (n : E₄) := coordinateCurvature (tensor L) 0 (Antipodal.longitudeX,n.1) (Antipodal.longitudeY,n.2)
  have hk (n : E₄) : K (G s) (-n)=K (H s) n := by
    have e := LinearCoordinates.curvature_pull_zero reflectionEquiv hd (Antipodal.longitudeX,n.1) (Antipodal.longitudeY,n.2)
    rw [reflect_field ht a hi s q v] at e
    exact e.symm
  change sInf (K (G s) '' closedBall 0 r)=sInf (K (H s) '' closedBall 0 r)
  congr 1
  ext z
  constructor <;> rintro ⟨n,hn,rfl⟩
  · exact ⟨-n,by simpa [mem_closedBall,dist_zero_right] using hn,by simpa using (hk (-n)).symm⟩
  · exact ⟨-n,by simpa [mem_closedBall,dist_zero_right] using hn,hk n⟩

theorem tiltedQuadratic_equator_reflect {t : ℝ} (ht : 0<t) (A B c d : ℝ) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hi : ReflectionInvariant f) (q v : Angle) :
    tiltedQuadratic ht ![A,B,c,d] hf (-q) v=tiltedQuadratic ht ![A,B,c,-d] hf q v := by
  have cont (w : AmplitudeSpace) (a : Angle) : Continuous (fun z => tiltedQuadratic ht w hf a z) :=
    ((tiltedQuadratic_smooth ht w hf).comp (contDiff_const.prodMk contDiff_id)).continuous
  apply dense_genericPhase.induction (P:=fun z => tiltedQuadratic ht ![A,B,c,d] hf (-q) z=tiltedQuadratic ht ![A,B,c,-d] hf q z) _ (isClosed_eq (cont _ _) (cont _ _)) v
  intro z hz
  rw [tiltedQuadratic_actual ht _ hf _ z hz (r:=1) zero_lt_one,tiltedQuadratic_actual ht _ hf _ z hz (r:=1) zero_lt_one]
  exact congrArg (·/2) ((actualMinimum_equator_reflect ht ⟨A,B,c,d⟩ hf hi 1 q z).iteratedDeriv_eq 2)

end Petersen.MixedHalfTurn
