import Petersen.CertificateQuarterTurn

/-! # The second normalized axis test on the rotated global family -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix MetricFamily Perturbation Filter Topology
open scoped Matrix Manifold

def quarterManifold (p : Petersen.Total) : Petersen.Total := (quarterSphere p.1,quarterSphere p.2)
def quarterColumnD (p : Petersen.Total) : E₄ →L[ℝ] E₄ := (quarterSphereD p.1).prodMap (quarterSphereD p.2)

theorem quarterManifold_differential (p : Petersen.Total) :
    mfderiv totalModel totalModel quarterManifold p = quarterColumnD p :=
  mfderiv_prodMap (quarterSphere_smooth.mdifferentiable (by simp) p.1)
    (quarterSphere_smooth.mdifferentiable (by simp) p.2)

theorem quarterManifold_point (p : Petersen.Total) :
    Cheeger.ambientPoint (quarterManifold p) = quarterPair (Cheeger.ambientPoint p) :=
  Prod.ext (quarterSphere_point _) (quarterSphere_point _)

theorem quarterColumn_spec (p : Petersen.Total) (X : E₄) :
    Cheeger.ambientD (quarterManifold p) (quarterColumnD p X) = quarterPair (Cheeger.ambientD p X) :=
  Prod.ext (quarterSphereD_spec _ _) (quarterSphereD_spec _ _)

abbrev yPoint {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) := quarterManifold (rayManifoldPoint hc d t)
abbrev yColumn {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 4) : E₄ :=
  quarterColumnD (rayManifoldPoint hc d t) (manifoldColumn hc d t i)
abbrev yBase {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 2) : E₂ :=
  quarterSphereD (rayManifoldPoint hc d t).1 (baseFrame d t i)
abbrev yFiber {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 2) : E₂ :=
  quarterSphereD (rayManifoldPoint hc d t).2 (fiberFrame hc d t i)

theorem yColumn_base {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 2) :
    yColumn hc d t (iBase i)=(yBase hc d t i,0) := by
  rw [yColumn,manifoldColumn_base]
  exact Prod.ext rfl (quarterSphereD (rayManifoldPoint hc d t).2).map_zero
theorem yColumn_vertical {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 2) :
    yColumn hc d t (iVert i)=(0,yFiber hc d t i) := by
  rw [yColumn,manifoldColumn_vertical]
  exact Prod.ext (quarterSphereD (rayManifoldPoint hc d t).1).map_zero rfl

private theorem y_prescribed {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t q : ℝ) (i j : Fin 4) :
    prescribed (t:=1) (by norm_num) pureAmplitudes uncorrected q (yPoint hc d t)
        (yColumn hc d t i) (yColumn hc d t j) =
      rayInitial c s d t i j+q*rayLinear .y c s d t i j+q^2*rayQuadratic .y c s d t i j := by
  simp only [prescribed,Cheeger.totalPair,yColumn,yPoint,quarterColumn_spec,quarterManifold_point,
    rayManifoldPoint_ambient,ambient_manifoldColumn,quarterPair_metric,rayLinear_y_rotated,
    rayInitial,realMetricRay_eq_metric hc,rayQuadratic,raySecond,Axis.direction,uncorrected,
    Perturbation.third,zero_smul,LinearMap.zero_apply,mul_zero,add_zero]
  rw [quarterPair_second _ _ _ (uncorrected (yPoint hc d t))]
  rfl

private theorem y_mixed_block {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t q : ℝ) :
    frameMixedBlock (t:=1) (by norm_num) pureAmplitudes uncorrected q (yPoint hc d t) (yBase hc d t) (yFiber hc d t) =
    blockPolynomial (rayMixedBlock c s d t) (mixedEntries (rayLinear .y c s d t))
      (mixedEntries (rayQuadratic .y c s d t)) q := by
  ext i j
  simpa only [yColumn_base,yColumn_vertical] using y_prescribed hc d t q (iBase i) (iVert j)

private theorem y_vertical_block {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t q : ℝ) :
    frameVerticalBlock (t:=1) (by norm_num) pureAmplitudes uncorrected q (yPoint hc d t) (yFiber hc d t) =
    blockPolynomial (rayVerticalBlock c s d t) (verticalEntries (rayLinear .y c s d t))
      (verticalEntries (rayQuadratic .y c s d t)) q := by
  ext i j
  simpa only [yColumn_vertical] using y_prescribed hc d t q (iVert i) (iVert j)

private theorem y_base_block {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t q : ℝ) :
    frameBaseBlock (t:=1) pureAmplitudes q (yPoint hc d t) (yBase hc d t) =
    blockPolynomial (baseConstant c s d t) (baseLinear c s d t) (baseQuadratic c s d t) q := by
  rw [←ray_base_block hc d t q]
  ext i j
  simp only [frameBaseBlock,Matrix.of_apply,yPoint,quarterManifold,yBase,quarterSphere_point]
  let p := (rayManifoldPoint hc d t).1
  exact (congrArg₂ (base (quarterTurn (Cheeger.point p)) 1 pureAmplitudes.c q)
    (quarterSphereD_spec p (baseFrame d t i)) (quarterSphereD_spec p (baseFrame d t j))).trans
    (quarterPair_base _ _ _ 1 _ q)

theorem chartSchurMetric_y_global {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t q : ℝ)
    (hn : IsUnit (rayVerticalBlock c s d t).det) (i j : Fin 4) :
    chartSchurMetric .y c s d t q i j = assembled (t:=1) (by norm_num) pureAmplitudes uncorrected q
      (yPoint hc d t) (yColumn hc d t i) (yColumn hc d t j) := by
  let p := yPoint hc d t
  let u := yBase hc d t
  let v := yFiber hc d t
  have hframe : IsUnit (frameRows v).det := by
    have h := y_vertical_block hc d t 0
    rw [blockPolynomial_zero,frameVertical_eq] at h
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply hn.ne_zero
    rw [← h,Matrix.det_mul,Matrix.det_mul]
    change det (frameRows v) * _ * _ = 0
    simp [hz]
  have hbase (k : Fin 2) : (iBase k).val<2 := k.isLt
  have hver (k : Fin 2) : ¬ (iVert k).val<2 := by simp [iVert]
  rcases splitIndex i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases splitIndex j with ⟨b,rfl⟩ | ⟨b,rfl⟩
  · simp only [chartSchurMetric,hbase,↓reduceDIte,yColumn_base]
    have hu := global_upper_in_frame (t:=1) (by norm_num) pureAmplitudes uncorrected q p u v hframe a b
    dsimp only [p,u,v] at hu
    rw [y_base_block,y_mixed_block,y_vertical_block] at hu
    exact hu
  · simp only [chartSchurMetric,hbase,hver,↓reduceDIte]
    rw [← y_prescribed hc d t q,yColumn_base,yColumn_vertical]
    exact global_mixed_in_frame (t:=1) (by norm_num) pureAmplitudes uncorrected q p u v a b
  · simp only [chartSchurMetric,hver,↓reduceDIte]
    have hsym : ∀ (i j : Fin 4), rayInitial c s d t i j+q*rayLinear .y c s d t i j+
        q^2*rayQuadratic .y c s d t i j = rayInitial c s d t j i+q*rayLinear .y c s d t j i+
          q^2*rayQuadratic .y c s d t j i := by
      intro i j
      simp only [← y_prescribed hc d t q,prescribed,Cheeger.totalPair]
      rw [Background.metric_symmetric,first_swap,second_swap,third_swap]
    rw [hsym,← y_prescribed hc d t q,yColumn_base,yColumn_vertical]
    exact global_mixed_rev_in_frame (t:=1) (by norm_num) pureAmplitudes uncorrected q p u v b a
  · simp only [chartSchurMetric,hver,↓reduceDIte]
    rw [← y_prescribed hc d t q,yColumn_vertical,yColumn_vertical]
    exact global_vertical_in_frame (t:=1) (by norm_num) pureAmplitudes uncorrected q p v a b

/-- The global uncorrected pure-(c,d) family on the y-axis test, evaluated
on normalized coordinate columns. -/
def globalYRayMetric {c s z : ℝ} (h : GenericAngle c s z) (d : Vec) (t q : ℝ) (i j : Fin 4) :=
  let hc : c^2+s^2=1 := by linarith [h.sin_sq,h.cos_sq]
  assembled (t:=1) (by norm_num) pureAmplitudes uncorrected q (yPoint hc d t)
    (yColumn hc d t i) (yColumn hc d t j)

/-- The spatial two-jet used by the certificate is the two-jet of the actual
second parameter derivative of the manifold metric on this slice. -/
theorem global_y_quadratic_jet {c s z : ℝ} (h : GenericAngle c s z) (d : Vec) (i j : Fin 4) :
    HasJet (fun t => iteratedDeriv 2 (fun q=>globalYRayMetric h d t q i j) 0 / 2)
      (assembledSecond .y c s d i j) := by
  apply (assembledSecond_derivatives h .y d i j).congr_germ
  filter_upwards [rayVertical_eventually_unit h d] with t ht
  congr 2
  funext q
  exact chartSchurMetric_y_global _ d t q ht i j

/-- The global cubic metric coefficient, before the freely prescribed
third-order correction, has the jet used in the y-axis curvature test. -/
theorem global_y_cubic_jet {c s z : ℝ} (h : GenericAngle c s z) :
    HasJet (fun t=> iteratedDeriv 3 (fun q=>globalYRayMetric h (basisDir 2) t q 0 0) 0/6)
      (thirdUpper00 .y c s) := by
  apply (thirdUpper00_derivatives h .y).congr_germ
  filter_upwards [rayVertical_eventually_unit h (basisDir 2)] with t ht
  congr 2
  funext q
  exact chartSchurMetric_y_global _ _ t q ht _ _

end Petersen.Certificate.BackgroundJets
