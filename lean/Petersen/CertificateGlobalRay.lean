import Petersen.CertificateGlobalFrame
import Petersen.CertificateSphereFrame
import Petersen.CertificateSchurCoordinates

/-! # The uncorrected pure-axis chart as a pullback of the global metric family -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix MetricFamily Perturbation Filter Topology
open scoped Matrix Manifold

def rayManifoldPoint {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) : Petersen.Total :=
  (samplePoint (c:=1) (s:=0) (by norm_num) (d 0) (d 1) t, samplePoint hc (d 2) (d 3) t)

def baseFrame (d : Vec) (t : ℝ) := sampleTangentFrame (c:=1) (s:=0) (by norm_num) (d 0) (d 1) t
def fiberFrame {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) := sampleTangentFrame hc (d 2) (d 3) t

def manifoldColumn {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) : Fin 4 → E₄ :=
  let u := baseFrame d t
  let v := fiberFrame hc d t
  ![(u 0,0),(u 1,0),(0,v 0),(0,v 1)]

@[simp] theorem rayManifoldPoint_ambient {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) :
    Cheeger.ambientPoint (rayManifoldPoint hc d t) = rayPoint c s d t := by
  simp [Cheeger.ambientPoint,rayManifoldPoint,samplePoint,rayPoint]

theorem ambient_manifoldColumn {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 4) :
    Cheeger.ambientD (rayManifoldPoint hc d t) (manifoldColumn hc d t i) = rayColumn c s d t i := by
  have he (p : Petersen.Total) (X : E₄) : Cheeger.ambientD p X =
      (Cheeger.sphereDifferential p.1 X.1,Cheeger.sphereDifferential p.2 X.2) := rfl
  have hz (p : Sphere₂) : Cheeger.sphereDifferential p (0:E₂)=0 :=
    (show E₂ →L[ℝ] Background.Vec from Cheeger.sphereDifferential p).map_zero
  rw [he]
  fin_cases i <;> simp [rayManifoldPoint,manifoldColumn,rayColumn,coordinateColumns,
    baseFrame,fiberFrame]
  · exact ⟨sampleTangentFrame_spec _ _ _ _ 0,hz _⟩
  · exact ⟨sampleTangentFrame_spec _ _ _ _ 1,hz _⟩
  · exact ⟨hz _,sampleTangentFrame_spec _ _ _ _ 0⟩
  · exact ⟨hz _,sampleTangentFrame_spec _ _ _ _ 1⟩

def uncorrected (_ : Petersen.Total) : CorrectionValues := ⟨0,0,0,0,0,0⟩

theorem rayLinear_x_global (c s : ℝ) (d : Vec) (t : ℝ) (i j : Fin 4) :
    rayLinear .x c s d t i j =
      Perturbation.first (rayPoint c s d t) (t:=1) (by norm_num) pureAmplitudes
        (rayColumn c s d t i) (rayColumn c s d t j) := by
  let P := rayPoint c s d t
  let X := rayColumn c s d t
  let g := Background.metric P (t:=1) (by norm_num)
  let K := Background.rotation P
  let v := Perturbation.V P ez
  change g (X i) (K ez)*g (X j) (K ez) +
    (g (X i) (K ex)*g (X j) v + g (X j) (K ex)*g (X i) v)*(1/2) = _
  change _ = Perturbation.first P (t:=1) (by norm_num) pureAmplitudes (X i) (X j)
  simp [Perturbation.first,pureAmplitudes,sym_apply,flat,g,K,v,
    Background.metric_symmetric P (t:=1) (by norm_num) (X i),
    Background.metric_symmetric P (t:=1) (by norm_num) (X j)]
  ring

private theorem ray_prescribed {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t q : ℝ) (i j : Fin 4) :
    prescribed (t:=1) (by norm_num) pureAmplitudes uncorrected q (rayManifoldPoint hc d t)
        (manifoldColumn hc d t i) (manifoldColumn hc d t j) =
      rayInitial c s d t i j+q*rayLinear .x c s d t i j+q^2*rayQuadratic .x c s d t i j := by
  simp only [prescribed,Cheeger.totalPair,ambient_manifoldColumn,rayManifoldPoint_ambient,
    rayLinear_x_global,rayQuadratic,raySecond,Axis.direction]
  simp only [uncorrected,Perturbation.third,zero_smul,LinearMap.zero_apply,mul_zero,add_zero]
  rw [rayInitial,realMetricRay_eq_metric hc,pureSecond_global _ _ _ (uncorrected (rayManifoldPoint hc d t))]
  rfl

theorem manifoldColumn_base {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 2) :
    manifoldColumn hc d t (iBase i)=(baseFrame d t i,0) := by fin_cases i <;> rfl

theorem manifoldColumn_vertical {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 2) :
    manifoldColumn hc d t (iVert i)=(0,fiberFrame hc d t i) := by fin_cases i <;> rfl

private theorem ray_mixed_block {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t q : ℝ) :
    frameMixedBlock (t:=1) (by norm_num) pureAmplitudes uncorrected q (rayManifoldPoint hc d t)
      (baseFrame d t) (fiberFrame hc d t) =
    blockPolynomial (rayMixedBlock c s d t) (mixedEntries (rayLinear .x c s d t))
      (mixedEntries (rayQuadratic .x c s d t)) q := by
  ext i j
  simpa only [manifoldColumn_base,manifoldColumn_vertical] using ray_prescribed hc d t q (iBase i) (iVert j)

private theorem ray_vertical_block {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t q : ℝ) :
    frameVerticalBlock (t:=1) (by norm_num) pureAmplitudes uncorrected q (rayManifoldPoint hc d t) (fiberFrame hc d t) =
    blockPolynomial (rayVerticalBlock c s d t) (verticalEntries (rayLinear .x c s d t))
      (verticalEntries (rayQuadratic .x c s d t)) q := by
  ext i j
  simpa only [manifoldColumn_vertical] using ray_prescribed hc d t q (iVert i) (iVert j)



theorem momentum_z_base (P X : Background.Total) (hX : X.2=0) :
    Background.momentum P X 2 = (ez ⨯₃ P.1) ⬝ᵥ X.1 := by
  change (P.1 ⨯₃ X.1 + P.2 ⨯₃ X.2) 2 = _
  simp only [hX,map_zero,add_zero]
  change P.1 0*X.1 1-P.1 1*X.1 0 = _
  simp [ez,crossProduct]
  ring_nf
  rfl

theorem ray_base_block {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t q : ℝ) :
    frameBaseBlock (t:=1) pureAmplitudes q (rayManifoldPoint hc d t) (baseFrame d t) =
    blockPolynomial (baseConstant c s d t) (baseLinear c s d t) (baseQuadratic c s d t) q := by
  let P := rayPoint c s d t
  let X := rayColumn c s d t
  have hx (i : Fin 2) : (X (iBase i)).2=0 := by fin_cases i <;> rfl
  have hframe (i : Fin 2) : Cheeger.sphereDifferential (rayManifoldPoint hc d t).1 (baseFrame d t i) =
      (X (iBase i)).1 := by
    have he := congrArg Prod.fst (ambient_manifoldColumn hc d t (iBase i))
    rw [manifoldColumn_base] at he
    exact he
  have hp : Cheeger.point (rayManifoldPoint hc d t).1=P.1 := congrArg Prod.fst (rayManifoldPoint_ambient hc d t)
  have hm (i : Fin 2) := momentum_z_base P (X (iBase i)) (hx i)
  have hd : (ez ⨯₃ P.1) ⬝ᵥ (ez ⨯₃ P.1) = 1-P.1 2*P.1 2 := by
    rw [cross_dot_cross]
    have h1 : P.1 ⬝ᵥ P.1=1 := sample_unit _ _ _ _ _ (by norm_num)
    have hz : ez ⬝ᵥ P.1 = P.1 2 := by simp [ez]; rfl
    rw [h1,show ez ⬝ᵥ ez=1 by norm_num [ez,Matrix.vec3_dotProduct],dotProduct_comm P.1 ez,hz]
    ring
  ext i j
  simp only [frameBaseBlock,Matrix.of_apply,hframe,hp,Perturbation.base,Perturbation.baseRound,
    pureAmplitudes,blockPolynomial,baseConstant,baseLinear,baseQuadratic,rayBaseTwo,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  change _ = (X (iBase i)).1 ⬝ᵥ (X (iBase j)).1/4 +
    q*(((ez ⨯₃ P.1) ⬝ᵥ (X (iBase i)).1)*((ez ⨯₃ P.1) ⬝ᵥ (X (iBase j)).1)/16) +
    q^2*((1/64)*(1-P.1 2*P.1 2)*Background.momentum P (X (iBase i)) 2*Background.momentum P (X (iBase j)) 2)
  rw [hm,hm,hd]
  ring



theorem splitIndex (i : Fin 4) : (∃ a, i=iBase a) ∨ (∃ a, i=iVert a) := by
  fin_cases i
  · exact Or.inl ⟨0,rfl⟩
  · exact Or.inl ⟨1,rfl⟩
  · exact Or.inr ⟨0,rfl⟩
  · exact Or.inr ⟨1,rfl⟩

theorem chartSchurMetric_x_global {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (t q : ℝ)
    (hn : IsUnit (rayVerticalBlock c s d t).det) (i j : Fin 4) :
    chartSchurMetric .x c s d t q i j = assembled (t:=1) (by norm_num) pureAmplitudes uncorrected q
      (rayManifoldPoint hc d t) (manifoldColumn hc d t i) (manifoldColumn hc d t j) := by
  let p := rayManifoldPoint hc d t
  let u := baseFrame d t
  let v := fiberFrame hc d t
  have hframe : IsUnit (frameRows v).det := by
    have h := ray_vertical_block hc d t 0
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
  · simp only [chartSchurMetric,hbase,↓reduceDIte,manifoldColumn_base]
    rw [← global_upper_in_frame (t:=1) (by norm_num) pureAmplitudes uncorrected q p u v hframe a b]
    rw [ray_base_block,ray_mixed_block,ray_vertical_block]
    rfl
  · simp only [chartSchurMetric,hbase,hver,↓reduceDIte]
    rw [← ray_prescribed hc d t q,manifoldColumn_base,manifoldColumn_vertical]
    exact global_mixed_in_frame (t:=1) (by norm_num) pureAmplitudes uncorrected q p u v a b
  · simp only [chartSchurMetric,hver,↓reduceDIte]
    have hsym : ∀ (i j : Fin 4), rayInitial c s d t i j+q*rayLinear .x c s d t i j+
        q^2*rayQuadratic .x c s d t i j = rayInitial c s d t j i+q*rayLinear .x c s d t j i+
          q^2*rayQuadratic .x c s d t j i := by
      intro i j
      simp only [← ray_prescribed hc d t q,prescribed,Cheeger.totalPair]
      rw [Background.metric_symmetric,first_swap,second_swap,third_swap]
    rw [hsym,← ray_prescribed hc d t q,manifoldColumn_base,manifoldColumn_vertical]
    exact global_mixed_rev_in_frame (t:=1) (by norm_num) pureAmplitudes uncorrected q p u v b a
  · simp only [chartSchurMetric,hver,↓reduceDIte]
    rw [← ray_prescribed hc d t q,manifoldColumn_vertical,manifoldColumn_vertical]
    exact global_vertical_in_frame (t:=1) (by norm_num) pureAmplitudes uncorrected q p v a b

/-- The global uncorrected pure-(c,d) family on the x-axis test, evaluated
on normalized coordinate columns. -/
def globalRayMetric {c s z : ℝ} (h : GenericAngle c s z) (d : Vec) (t q : ℝ) (i j : Fin 4) :=
  let hc : c^2+s^2=1 := by linarith [h.sin_sq,h.cos_sq]
  assembled (t:=1) (by norm_num) pureAmplitudes uncorrected q (rayManifoldPoint hc d t)
    (manifoldColumn hc d t i) (manifoldColumn hc d t j)

/-- The spatial two-jet used by the certificate is the two-jet of the actual
second parameter derivative of the manifold metric on this slice. -/
theorem global_quadratic_jet {c s z : ℝ} (h : GenericAngle c s z) (d : Vec) (i j : Fin 4) :
    HasJet (fun t => iteratedDeriv 2 (fun q=>globalRayMetric h d t q i j) 0 / 2)
      (assembledSecond .x c s d i j) := by
  apply (assembledSecond_derivatives h .x d i j).congr_germ
  filter_upwards [rayVertical_eventually_unit h d] with t ht
  congr 2
  funext q
  exact chartSchurMetric_x_global _ d t q ht i j

/-- The global cubic metric coefficient, before the freely prescribed
third-order correction, has the jet used in the x-axis curvature test. -/
theorem global_cubic_jet {c s z : ℝ} (h : GenericAngle c s z) :
    HasJet (fun t=> iteratedDeriv 3 (fun q=>globalRayMetric h (basisDir 2) t q 0 0) 0/6)
      (thirdUpper00 .x c s) := by
  apply (thirdUpper00_derivatives h .x).congr_germ
  filter_upwards [rayVertical_eventually_unit h (basisDir 2)] with t ht
  congr 2
  funext q
  exact chartSchurMetric_x_global _ _ t q ht _ _

end Petersen.Certificate.BackgroundJets
