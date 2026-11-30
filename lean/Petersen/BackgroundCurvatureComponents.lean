import Petersen.CheegerCurvature
import Petersen.AtlasComparison
import Petersen.CertificateMetricRay

/-! # From a smooth coordinate metric to its bivector curvature matrix -/

noncomputable section
namespace Petersen.BackgroundCurvature
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100
set_option maxHeartbeats 400000
open Petersen.Certificate.CheegerCurvature
open Petersen.Certificate.BackgroundJets
open FlatCoordinates Matrix
open scoped ContDiff Matrix

abbrev Index := Fin 4
abbrev Coords := Fin 4 → ℝ

def idx : FrameIndex ≃ Fin 4 := finSumFinEquiv

def axis (i : Index) : E₄ := coordBasis (idx.symm i)

def vector (x : Coords) : E₄ := ∑ i, x i • axis i

private theorem alternation (x y : Coords) (T : Index → Index → ℝ) :
    (∑ i, ∑ j, area x y i j*T i j) =
      ∑ k : Ix, area x y (pairs k).1 (pairs k).2 *
        (T (pairs k).1 (pairs k).2 - T (pairs k).2 (pairs k).1) := by
  simp [Fin.sum_univ_succ,area,pairs]
  ring

/-- Evaluating an alternated bilinear form on two coordinate vectors only
uses the six minors of the two-by-four matrix of the vector components. -/
private theorem wedge_sum (F : E₄ →ₗ[ℝ] E₄ →ₗ[ℝ] ℝ) (x y : Coords) :
    F (vector x) (vector y) - F (vector y) (vector x) =
      ∑ k : Ix, area x y (pairs k).1 (pairs k).2 *
        (F (axis (pairs k).1) (axis (pairs k).2) - F (axis (pairs k).2) (axis (pairs k).1)) := by
  let T (i j : Index) := F (axis i) (axis j)
  have eval (a b : Coords) : F (vector a) (vector b) = ∑ i, ∑ j, a i*b j*T i j := by
    simp [vector,map_sum,LinearMap.sum_apply,Finset.mul_sum,T,mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  rw [eval,eval,← alternation x y T]
  simp only [area,sub_mul,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

abbrev Four := E₄ →ₗ[ℝ] E₄ →ₗ[ℝ] E₄ →ₗ[ℝ] E₄ →ₗ[ℝ] ℝ

/-- Alternate a four-linear form in each of its two argument pairs. -/
def alternatingPart (T : Four) (a b c d : E₄) : ℝ :=
  T a b c d - T b a c d - (T a b d c - T b a d c)

private def evaluateLast (T : Four) (c d : E₄) : E₄ →ₗ[ℝ] E₄ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => T a b c d)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem double_wedge_sum (T : Four) (x y : Coords) :
    alternatingPart T (vector x) (vector y) (vector x) (vector y) =
      ∑ i : Ix, ∑ j : Ix, area x y (pairs i).1 (pairs i).2 * area x y (pairs j).1 (pairs j).2 *
        alternatingPart T (axis (pairs i).1) (axis (pairs i).2) (axis (pairs j).1) (axis (pairs j).2) := by
  let A := vector x
  let B := vector y
  have heval (c d : E₄) : T A B c d - T B A c d =
      ∑ i : Ix, area x y (pairs i).1 (pairs i).2 * (T (axis (pairs i).1) (axis (pairs i).2) c d -
        T (axis (pairs i).2) (axis (pairs i).1) c d) := wedge_sum (evaluateLast T c d) x y
  change ((T A) B) A B - ((T B) A) A B - (((T A) B) B A - ((T B) A) B A) = _
  rw [heval A B,heval B A,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let U := axis (pairs i).1
  let V := axis (pairs i).2
  let w := area x y (pairs i).1 (pairs i).2
  change w*(T U V A B-T V U A B)-w*(T U V B A - T V U B A) = _
  have h := wedge_sum (T U V-T V U) x y
  change (T U V A B - T V U A B) - (T U V B A - T V U B A) = _ at h
  rw [← mul_sub,h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change w*(area x y _ _ * alternatingPart T U V _ _) = w*area x y _ _*alternatingPart T U V _ _
  ring

private def makeFour (F : E₄ → E₄ → E₄ → E₄ → ℝ)
    (A1 : ∀ a b u v w, F (a+b) u v w = F a u v w + F b u v w)
    (S1 : ∀ (r : ℝ) a u v w, F (r • a) u v w = r*F a u v w)
    (A2 : ∀ a b u v w, F u (a+b) v w = F u a v w + F u b v w)
    (S2 : ∀ (r : ℝ) a u v w, F u (r • a) v w = r*F u a v w)
    (A3 : ∀ a b u v w, F u v (a+b) w = F u v a w + F u v b w)
    (S3 : ∀ (r : ℝ) a u v w, F u v (r • a) w = r*F u v a w)
    (A4 : ∀ a b u v w, F u v w (a+b) = F u v w a + F u v w b)
    (S4 : ∀ (r : ℝ) a u v w, F u v w (r • a) = r*F u v w a) : Four :=
  LinearMap.mk₂ ℝ (fun a b => LinearMap.mk₂ ℝ (F a b) (fun u v w => A3 u v a b w)
    (fun r u w => S3 r u a b w) (fun u v w => A4 v w a b u) (fun r u v => S4 r v a b u))
    (by intro a b u; apply LinearMap.ext; intro v; apply LinearMap.ext; intro w; exact A1 a b u v w)
    (by intro r a u; apply LinearMap.ext; intro v; apply LinearMap.ext; intro w; exact S1 r a u v w)
    (by intro u a b; apply LinearMap.ext; intro v; apply LinearMap.ext; intro w; exact A2 a b u v w)
    (by intro r u a; apply LinearMap.ext; intro v; apply LinearMap.ext; intro w; exact S2 r a u v w)

abbrev Cov := FrameIndex → ℝ
abbrev Mat := Matrix FrameIndex FrameIndex ℝ
abbrev Bil := E₄ →L[ℝ] E₄ →L[ℝ] ℝ
abbrev OneJet := E₄ →L[ℝ] Bil
abbrev TwoJet := E₄ →L[ℝ] OneJet

def invPair (M : Mat) : Cov →ₗ[ℝ] Cov →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => u ⬝ᵥ M *ᵥ v) (by intros; simp [add_dotProduct])
    (by intros; simp [smul_dotProduct]) (by intros; simp [Matrix.mulVec_add,dotProduct_add])
    (by intros; simp [Matrix.mulVec_smul,dotProduct_smul])

theorem invPair_sum (M : Mat) (u v : Cov) :
    invPair M u v = ∑ i, ∑ j, M i j*(u i*v j) := by
  simp only [invPair,LinearMap.mk₂_apply,dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem invPair_symm (M : Mat) (hM : Mᵀ = M) (u v : Cov) :
    invPair M u v = invPair M v u := by
  rw [invPair_sum,invPair_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : M j i = M i j := congrFun (congrFun hM i) j
  rw [hij]; ring

/-- Christoffel covector evaluated on the coordinate basis. -/
def connection (D : OneJet) : E₄ →ₗ[ℝ] E₄ →ₗ[ℝ] Cov :=
  LinearMap.mk₂ ℝ (fun a b i => (D a b (coordBasis i)+D b a (coordBasis i)-D (coordBasis i) a b)/2)
    (by intros; ext i; simp; ring) (by intros; ext i; simp; ring)
    (by intros; ext i; simp; ring) (by intros; ext i; simp; ring)

def raw (D : OneJet) (H : TwoJet) (M : Mat) (a b c d : E₄) :=
  (H b c a d + invPair M (connection D a d) (connection D b c))/2

def curvatureFour (D : OneJet) (H : TwoJet) (M : Mat) : Four :=
  makeFour (raw D H M)
    (by intros; simp [raw]; ring) (by intros; simp [raw]; ring)
    (by intros; simp [raw]; ring) (by intros; simp [raw]; ring)
    (by intros; simp [raw]; ring) (by intros; simp [raw]; ring)
    (by intros; simp [raw]; ring) (by intros; simp [raw]; ring)

private theorem curvatureFour_apply (D : OneJet) (H : TwoJet) (M : Mat) (a b c d : E₄) :
    curvatureFour D H M a b c d = raw D H M a b c d := rfl

theorem alt_eq (D : OneJet) (H : TwoJet) (M : Mat) (hM : Mᵀ=M) (a b c d : E₄) :
    alternatingPart (curvatureFour D H M) a b c d =
      (H b c a d + H a d b c - H b d a c - H a c b d)/2 +
      (invPair M (connection D a d) (connection D b c) -
        invPair M (connection D a c) (connection D b d)) := by
  simp only [alternatingPart,curvatureFour_apply,raw]
  rw [invPair_symm M hM (connection D b d),invPair_symm M hM (connection D b c)]
  ring

private theorem d_apply {G : E₄ → Bil} (h : ContDiff ℝ ∞ G) (x k a b : E₄) :
    direction k (fun y => G y a b) x = fderiv ℝ G x k a b := by
  have h₁ := (h.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have hf := h₁.clm_apply (hasFDerivAt_const b x)
  simpa [direction] using congrArg (fun L : E₄ →L[ℝ] ℝ => L k) hf.fderiv

private theorem dd_apply {G : E₄ → Bil} (h : ContDiff ℝ ∞ G) (x k l a b : E₄) :
    direction k (direction l (fun y => G y a b)) x = fderiv ℝ (fderiv ℝ G) x k l a b := by
  rw [funext fun y => d_apply h y l a b]
  have h₁ := ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have h₂ := (h₁.clm_apply (hasFDerivAt_const l x)).clm_apply (hasFDerivAt_const a x)
  have hd := h₂.clm_apply (hasFDerivAt_const b x)
  simpa [direction] using congrArg (fun L : E₄ →L[ℝ] ℝ => L k) hd.fderiv

private theorem connection_apply {G : E₄ → Bil} (h : ContDiff ℝ ∞ G) (a b : E₄) (i : FrameIndex) :
    connection (fderiv ℝ G 0) a b i = christoffel (tensor G) 0 a b (coordBasis i) := by
  simp only [connection,LinearMap.mk₂_apply,christoffel,tensor,d_apply h]

theorem jet_curvature {G : E₄ → Bil} (h : ContDiff ℝ ∞ G) (hsym : ∀ z a b, G z a b = G z b a)
    (a b : E₄) :
    coordinateCurvature (tensor G) 0 a b = alternatingPart
      (curvatureFour (fderiv ℝ G 0) (fderiv ℝ (fderiv ℝ G) 0) (metricMatrix (tensor G) 0)⁻¹)
      a b a b := by
  let M := metricMatrix (tensor G) 0
  have hm : Mᵀ=M := Matrix.ext fun i j => hsym 0 (coordBasis j) (coordBasis i)
  have hinv : M⁻¹ᵀ=M⁻¹ := by rw [Matrix.transpose_nonsing_inv,hm]
  have hs (a b c d : E₄) : fderiv ℝ (fderiv ℝ G) 0 a b c d =
      fderiv ℝ (fderiv ℝ G) 0 a b d c := by
    rw [← dd_apply h,← dd_apply h,funext fun z => hsym z c d]
  have hf := h.contDiffAt (x := 0) |>.isSymmSndFDerivAt (by simp; decide)
  have hswap := hf a b
  have hΓ (k : E₄) : christoffel (tensor G) 0 b a k = christoffel (tensor G) 0 a b k := by
    unfold christoffel tensor
    rw [funext fun z => hsym z b a]
    ring
  change coordinateCurvature (tensor G) 0 a b = alternatingPart (curvatureFour _ _ M⁻¹) a b a b
  rw [alt_eq _ _ _ hinv]
  unfold coordinateCurvature principalCurvature
  simp only [tensor,dd_apply h]
  rw [← hswap,hs a b b a]
  simp only [invPair_sum,connection_apply h,hΓ,mul_sub,Finset.sum_sub_distrib]
  dsimp only [M]
  ring

/-- Comparing the inverse metric and both spatial derivatives on a basis suffices
for identifying the complete sectional numerator at arbitrary tangent vectors. -/
theorem curvature_from_entries (c s : ℝ) {G : E₄ → Bil} (h : ContDiff ℝ ∞ G)
    (hsym : ∀ z a b, G z a b = G z b a)
    (hD : ∀ i j k, fderiv ℝ G 0 (axis k) (axis i) (axis j) = dMetric c s i j k)
    (hH : ∀ i j k l, fderiv ℝ (fderiv ℝ G) 0 (axis k) (axis l) (axis i) (axis j) =
      ddMetric c s i j k l)
    (hM : ∀ i j, (metricMatrix (tensor G) 0)⁻¹ (idx.symm i) (idx.symm j) = cometric c s i j)
    (x y : Coords) : coordinateCurvature (tensor G) 0 (vector x) (vector y) =
      chartNumerator c s x y := by
  rw [jet_curvature h hsym,double_wedge_sum]
  unfold chartNumerator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  let M := metricMatrix (tensor G) 0
  have hm : Mᵀ=M := Matrix.ext fun a b => hsym 0 (coordBasis b) (coordBasis a)
  have hΓ (a b l : Index) : connection (fderiv ℝ G 0) (axis a) (axis b) (idx.symm l) =
      gamma c s a b l := by
    unfold gamma
    change (fderiv ℝ G 0 (axis a) (axis b) (axis l) + fderiv ℝ G 0 (axis b) (axis a) (axis l) -
      fderiv ℝ G 0 (axis l) (axis a) (axis b))/2 = _
    rw [hD,hD,hD]
  have changeIndex (f : FrameIndex → ℝ) : ∑ i, f i = ∑ i, f (idx.symm i) := (idx.symm.sum_comp f).symm
  change alternatingPart (curvatureFour _ _ M⁻¹) _ _ _ _ = _
  rw [alt_eq _ _ _ (by rw [Matrix.transpose_nonsing_inv,hm])]
  simp only [hH,invPair_sum,riemann,mul_sub,Finset.sum_sub_distrib]
  congr 2 <;> rw [changeIndex] <;> apply Finset.sum_congr rfl <;> intro k _ <;>
    rw [changeIndex] <;> apply Finset.sum_congr rfl <;> intro l _ <;>
    simp only [M,hM,hΓ]

@[simp] theorem vector_basis (i : Index) : vector (basisDir i) = axis i := by
  classical
  simp [vector,basisDir,ite_smul]

@[simp] theorem vector_add (u v : Coords) : vector (u+v) = vector u + vector v := by
  simp [vector,add_smul,Finset.sum_add_distrib]

private theorem ray_deriv {f : E₄ → ℝ} (h : ContDiff ℝ ∞ f) (v : E₄) (t : ℝ) :
    deriv (fun r : ℝ => f (r • v)) t = fderiv ℝ f (t • v) v := by
  have hd : HasDerivAt (fun r : ℝ => r • v) v t := by simpa using (hasDerivAt_id' t).smul_const v
  exact ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).deriv

theorem ray_jets {G : E₄ → Bil} (h : ContDiff ℝ ∞ G) (v a b : E₄) :
    let f := fun r : ℝ => G (r • v) a b
    deriv f 0 = fderiv ℝ G 0 v a b ∧ iteratedDeriv 2 f 0 = fderiv ℝ (fderiv ℝ G) 0 v v a b := by
  let F := fun z => G z a b
  have hF : ContDiff ℝ ∞ F := (h.clm_apply contDiff_const).clm_apply contDiff_const
  have hd : ContDiff ℝ ∞ (direction v F) :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  dsimp only
  constructor
  · simpa only [zero_smul] using (ray_deriv hF v 0).trans (d_apply h (0 • v) v a b)
  · rw [iteratedDeriv_succ,iteratedDeriv_one,funext (ray_deriv hF v)]
    change deriv (fun r : ℝ => direction v F (r • v)) 0 = _
    rw [ray_deriv hd,zero_smul]
    exact dd_apply h 0 v v a b

/-- The radial coordinate metric entries determine their full first and
second derivatives through polarization. -/
theorem spatial_derivatives {c s : ℝ} (hc : c^2+s^2=1) {G : E₄ → Bil} (h : ContDiff ℝ ∞ G)
    (hray : ∀ d i j t, G (t • vector d) (axis i) (axis j) = realMetricRay c s d i j t) :
    (∀ i j k, fderiv ℝ G 0 (axis k) (axis i) (axis j) = dMetric c s i j k) ∧
    (∀ i j k l, fderiv ℝ (fderiv ℝ G) 0 (axis k) (axis l) (axis i) (axis j) = ddMetric c s i j k l) := by
  have hjet (d : Coords) (i j : Index) := metricJet_derivatives hc d i j
  have hj (d : Coords) (i j : Index) :
      (metricJet c s d i j).linear = fderiv ℝ G 0 (vector d) (axis i) (axis j) ∧
      (metricJet c s d i j).quadratic = fderiv ℝ (fderiv ℝ G) 0 (vector d) (vector d) (axis i) (axis j)/2 := by
    have he := funext fun t => (hray d i j t).trans (realMetricRay_eq_metric hc d i j t)
    obtain ⟨hu,hv⟩ := hjet d i j
    rw [← he] at hu hv
    obtain ⟨h₁,h₂⟩ := ray_jets h (vector d) (axis i) (axis j)
    exact ⟨hu.trans h₁,hv.trans (congrArg (·/2) h₂)⟩
  constructor
  · intro i j k
    simpa [dMetric] using (hj (basisDir k) i j).1.symm
  · intro i j k l
    unfold ddMetric
    rw [(hj _ _ _).2,(hj _ _ _).2,(hj _ _ _).2]
    simp only [vector_add,vector_basis,map_add,ContinuousLinearMap.add_apply]
    rw [(h.contDiffAt (x := 0)).isSymmSndFDerivAt (by simp; decide) (axis l) (axis k)]
    ring

def gram (c s : ℝ) : Matrix Index Index ℝ := Matrix.of fun i j => (metricJet c s 0 i j).value

theorem gram_inverse {c s : ℝ} (hc : c^2+s^2=1) :
    gram c s * (Matrix.of (cometric c s) : Matrix Index Index ℝ) = 1 := by
  generalize hd : 4-c*c = D
  have hpos : 0 < D := by nlinarith [sq_nonneg s]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gram,Matrix.mul_apply,Fin.sum_univ_succ,metricJet,sphere,cometric,dot3,cross3,
      Certificate.BackgroundJets.scalar,axisCorrection,reciprocal,
      (show ∀ v w : Certificate.Jet₂, v+w=v.add w from fun _ _ => rfl),
      (show ∀ v w : Certificate.Jet₂, v*w=v.mul w from fun _ _ => rfl),
      (show ∀ v w : Certificate.Jet₂, v-w=v.sub w from fun _ _ => rfl),
      Certificate.Jet₂.mul,Certificate.Jet₂.add,Certificate.Jet₂.sub,hd] <;>
    field_simp [hpos.ne'] <;> grind only

/-- A smooth symmetric field whose component rays are the actual Cheeger
metric rays has precisely the fully computed curvature numerator. -/
theorem curvature_of_metric_rays {c s : ℝ} (hc : c^2+s^2=1) {G : E₄ → Bil}
    (h : ContDiff ℝ ∞ G) (hsym : ∀ z a b, G z a b = G z b a)
    (hray : ∀ d i j t, G (t • vector d) (axis i) (axis j) = realMetricRay c s d i j t)
    (x y : Coords) : coordinateCurvature (tensor G) 0 (vector x) (vector y) = chartNumerator c s x y := by
  obtain ⟨hD,hH⟩ := spatial_derivatives hc h hray
  apply curvature_from_entries c s h hsym hD hH _ x y
  have hval (i j : Index) : G 0 (axis i) (axis j) = (metricJet c s 0 i j).value := by
    have hr := hray 0 i j 0
    obtain ⟨f,hf,hj⟩ := metricJet_correct (show 4-c*c ≠ 0 by nlinarith [sq_nonneg s]) 0 i j
    rw [← hj]
    simpa [Certificate.Jet₂.ofSmooth,hf] using hr
  have heq : metricMatrix (tensor G) 0 = (gram c s).submatrix idx idx := by
    ext i j
    simpa [axis] using hval (idx i) (idx j)
  have hinv : (metricMatrix (tensor G) 0)⁻¹ = (Matrix.of (cometric c s) : Matrix Index Index ℝ).submatrix idx idx := by
    apply Matrix.inv_eq_right_inv
    rw [heq,Matrix.submatrix_mul_equiv,gram_inverse hc,Matrix.submatrix_one_equiv]
  intro i j
  simp [hinv]

end Petersen.BackgroundCurvature
