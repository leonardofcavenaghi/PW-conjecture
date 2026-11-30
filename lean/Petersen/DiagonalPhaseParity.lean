import Petersen.OrientedDiagonalPhase

/-! # Reversal of both angular orientations in the genuine mixed phase profile -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart FlatCoordinates Filter Topology Metric Reflection
open GaugeComparison Certificate.BackgroundJets Coefficients BackgroundCurvature
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total
private def reverseAngles : E₄ ≃L[ℝ] E₄ := (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ E₂)

private theorem reverse_param {n : Vec} (hn : n ⬝ᵥ n=1) (P : T) (b : Vec) (x : E₄) :
    AngularChart.param (both n P) (reflect n b) (reverseAngles x)=both n (AngularChart.param P b x) := by
  apply Prod.ext <;> change sphereVector _ _ _ _=reflect n (sphereVector _ _ _ _) <;>
    simp [sphereVector,circle,reverseAngles,both,map_add,map_smul,cross_reflect hn,PiLp.neg_apply]

private theorem reverse_deriv {n : Vec} (hn : n ⬝ᵥ n=1) (P : T) (b : Vec) (x u : E₄) :
    fderiv ℝ (AngularChart.param (both n P) (reflect n b)) (reverseAngles x) (reverseAngles u)=
    both n (fderiv ℝ (AngularChart.param P b) x u) := by
  let R := (both n).toContinuousLinearMap
  have he : AngularChart.param (both n P) (reflect n b) ∘ reverseAngles=R ∘ AngularChart.param P b := funext (reverse_param hn P b)
  have hd:=congrArg (fun f=>fderiv ℝ f x) he
  dsimp only at hd
  rw [fderiv_comp x ((AngularChart.param_smooth _ _).differentiable (by simp) _) reverseAngles.differentiableAt,
    fderiv_comp x R.differentiableAt ((AngularChart.param_smooth _ _).differentiable (by simp) _),R.fderiv,reverseAngles.fderiv] at hd
  exact congrArg (fun L : E₄ →L[ℝ] T=>L u) hd

private theorem field_symmetric {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) {W : Axes} {q : ℝ}
    (hpos : Positive ht W q) (x U V : E₄) : field P b ht W q x U V=field P b ht W q x V U := by
  let Q:=AngularChart.param P b x
  have hv:=(hpos (sphereParam hp x)).isUnit_det
  simp only [sphereParam_ambient] at hv
  simp only [field,form,assemble,ContinuousLinearMap.bilinearComp_apply,blockCLM_apply]
  apply Schur.symmetric _ _ _ _ (vertical_symm Q.2 (fun U V=>prescribed_symmetric Q U V ht W q)) hv
  apply Matrix.IsSymm.ext
  intro i j
  by_cases h : i=j
  · subst j; rfl
  · simp [abBase,LinearMap.BilinForm.toMatrix'_apply,h,Ne.symm h]

set_option synthInstance.maxSize 20000 in
set_option maxSynthPendingDepth 100 in
private theorem graph_neg_vectors {M : MetricField} (hm : ContDiff ℝ ∞ M) (hs : ∀ x U V,M x U V=M x V U) (U V : E₄) :
    coordinateCurvature (tensor M) 0 (-U) (-V)=coordinateCurvature (tensor M) 0 U V := by
  rw [jet_curvature hm hs,jet_curvature hm hs]
  let K := curvatureFour (fderiv ℝ M 0) (fderiv ℝ (fderiv ℝ M) 0) (metricMatrix (tensor M) 0)⁻¹
  change alternatingPart K (-U) (-V) (-U) (-V)=alternatingPart K U V U V
  have hn (u : E₄) : K (-u)= -K u := map_neg K u
  simp only [alternatingPart,hn,map_neg,LinearMap.neg_apply,neg_neg]

private theorem mirror_phase (δ : ℝ) : both ey (phasePair δ)=phasePair (-δ) := by
  apply Prod.ext <;> ext i <;> fin_cases i <;> simp [both,phasePair,reflect_apply,ex,ey,dotProduct,Fin.sum_univ_three]; ring

set_option maxHeartbeats 800000 in
private theorem orientation_minimum {t : ℝ} (ht : 0<t) (A B r δ : ℝ) :
    minimum (phasePair (-δ)) ez ht (A • ez,B • ez) r =ᶠ[𝓝 0] minimum (phasePair δ) ez ht (A • ez,B • ez) r := by
  let W : Axes := (A • ez,B • ez)
  have hn : ey ⬝ᵥ ey=1 := by norm_num [ey,dotProduct,Fin.sum_univ_three,Matrix.cons_val]; rfl
  have hz : reflect ey ez=ez := by simp [reflect_apply,ey,ez,dotProduct,Fin.sum_univ_three]
  have hW : flipAxes ey W=W := by change (reflect ey (A • ez),reflect ey (B • ez))=_; simp only [map_smul,hz]; rfl
  have hp:=phasePair_equatorial (-δ)
  filter_upwards [eventually_positive ht W] with q hq
  let G:=field (phasePair (-δ)) ez ht W q
  have hfield : ChartCurvature.pull reverseAngles G=tensor (field (phasePair δ) ez ht W q) := by
    funext x U V
    have hparam:=reverse_param hn (phasePair δ) ez x
    have hd:=reverse_deriv hn (phasePair δ) ez x
    rw [mirror_phase,hz] at hparam hd
    simp only [ChartCurvature.pull,G,field,reverseAngles.fderiv,ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearEquiv.coe_coe,hparam,hd,tensor,form_reflect hn,hW]
  have he (v : E₄) : graph (phasePair (-δ)) ez ht W q (-v)=graph (phasePair δ) ez ht W q v := by
    have h:=LinearCoordinates.curvature_pull_zero reverseAngles ((field_smooth hp ht hq).differentiable (by simp) 0) ((longitudeX,v.1):E₄) ((longitudeY,v.2):E₄)
    rw [hfield] at h
    have hu (x y : E₂) : reverseAngles (x,y)=-((x,-y):E₄) := by simp [reverseAngles]
    rw [hu,hu,graph_neg_vectors (field_smooth hp ht hq) (field_symmetric hp ht hq)] at h
    exact h.symm
  change sInf (graph (phasePair (-δ)) ez ht W q '' closedBall 0 r)=sInf (graph (phasePair δ) ez ht W q '' closedBall 0 r)
  apply congrArg sInf
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩; exact ⟨-v,by simpa using hv,by simpa only [neg_neg] using (he (-v)).symm⟩
  · rintro ⟨v,hv,rfl⟩; exact ⟨-v,by simpa using hv,he v⟩

theorem phase_even {t : ℝ} (ht : 0<t) (A B r δ : ℝ) :
    phaseQuadratic ht A B r (-δ)=phaseQuadratic ht A B r δ := by
  rw [←normalized_canonical,←normalized_canonical,normalizedSecond,normalizedSecond,secondMinimum,secondMinimum,
    (orientation_minimum ht A B r δ).iteratedDeriv_eq 2]

theorem mixed_even {t : ℝ} (ht : 0<t) (r δ : ℝ) : mixedPhase ht r (-δ)=mixedPhase ht r δ := by
  simp only [mixedPhase,phase_even]

theorem mixed_periodic {t : ℝ} (ht : 0<t) (r : ℝ) : Function.Periodic (mixedPhase ht r) (2*Real.pi) := by
  intro δ
  rw [show δ+2*Real.pi=δ+Real.pi+Real.pi by ring,mixedPhase_half_turn,mixedPhase_half_turn,neg_neg]

end Petersen.DiagonalAxes
