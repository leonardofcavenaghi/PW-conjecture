import Petersen.CertificateRaySmooth
import Petersen.CertificateInitialJets
import Petersen.BackgroundCurvatureComponents

/-! # Actual Riemann curvature calculated from the normalized chart metric -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix RayDerivatives Filter Topology
open scoped Matrix ContDiff

abbrev Mat₄ := Matrix (Fin 4) (Fin 4) ℝ

def coeffAt (n : ℕ) (f : ℝ → ℝ) := iteratedDeriv n f 0 / (n.factorial : ℝ)

def spatialCoeff (ax : Axis) (c s : ℝ) (d : Vec) (i j : Fin 4) (n : ℕ) (q : ℝ) :=
  coeffAt n (fun t=>chartSchurMetric ax c s d t q i j)

def rayMatrix (ax : Axis) (c s q : ℝ) : Mat₄ := Matrix.of fun i j=>chartSchurMetric ax c s 0 0 q i j

def rayGamma (ax : Axis) (c s q : ℝ) (i j k : Fin 4) :=
  let d a b r := spatialCoeff ax c s (basisDir r) a b 1 q
  (d j k i+d i k j-d i j k)/2

def rayDD (ax : Axis) (c s q : ℝ) (i j k l : Fin 4) :=
  let Q (d : Vec) := spatialCoeff ax c s d i j 2 q
  Q (basisDir k+basisDir l)-Q (basisDir k)-Q (basisDir l)

def rayPrincipal (ax : Axis) (c s q : ℝ) (i j k l : Fin 4) :=
  let dd := rayDD ax c s q
  (dd i l j k+dd j k i l-dd i k j l-dd j l i k)/2

/-- Coordinate curvature component of the Schur metric. Spatial derivatives
of the genuine metric coefficients are recovered from its normalized rays. -/
def rayRiemann (ax : Axis) (c s q : ℝ) (i j k l : Fin 4) : ℝ :=
  let G := rayGamma ax c s q
  rayPrincipal ax c s q i j k l +
    ∑ a, ∑ b, (rayMatrix ax c s q)⁻¹ a b*(G i l a*G j k b-G i k a*G j l b)

theorem spatialCoeff_smooth {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis)
    (d : Vec) (i j : Fin 4) (n : ℕ) : ContDiffAt ℝ ∞ (spatialCoeff ax c s d i j n) 0 :=
  (spatial_smooth (chartSchurMetric_joint h ax d i j) n).div_const _

theorem rayGamma_smooth {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k : Fin 4) :
    ContDiffAt ℝ ∞ (fun q=>rayGamma ax c s q i j k) 0 :=
  (((spatialCoeff_smooth h ax _ _ _ 1).add (spatialCoeff_smooth h ax _ _ _ 1)).sub
    (spatialCoeff_smooth h ax _ _ _ 1)).div_const _

theorem rayDD_smooth {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    ContDiffAt ℝ ∞ (fun q=>rayDD ax c s q i j k l) 0 :=
  (((spatialCoeff_smooth h ax _ _ _ 2).sub (spatialCoeff_smooth h ax _ _ _ 2)).sub
    (spatialCoeff_smooth h ax _ _ _ 2))

theorem rayPrincipal_smooth {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    ContDiffAt ℝ ∞ (fun q=>rayPrincipal ax c s q i j k l) 0 :=
  ((((rayDD_smooth h ax _ _ _ _).add (rayDD_smooth h ax _ _ _ _)).sub
    (rayDD_smooth h ax _ _ _ _)).sub (rayDD_smooth h ax _ _ _ _)).div_const _

theorem rayMatrix_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    rayMatrix ax c s 0 = BackgroundCurvature.gram c s := by
  ext i j
  exact (chart_zero h ax 0 i j).value_zero.symm

theorem rayMatrix_unit {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    IsUnit (rayMatrix ax c s 0).det := by
  have hc : c^2+s^2=1 := by linarith [h.cos_sq,h.sin_sq]
  have he := congrArg Matrix.det (BackgroundCurvature.gram_inverse hc)
  rw [Matrix.det_mul,Matrix.det_one] at he
  rw [rayMatrix_zero h]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one he)

theorem rayMatrix_smooth {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun q=>rayMatrix ax c s q i j) 0 :=
  (chartSchurMetric_joint h ax 0 i j).comp (f:=fun q=>(0,q)) 0 (contDiffAt_const.prodMk contDiffAt_id)

theorem matrixInverse_smoothAt {M : ℝ → Mat₄} {x : ℝ}
    (hm : ∀ a b, ContDiffAt ℝ ∞ (fun q=>M q a b) x) (hdet : (M x).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun q=>(M q)⁻¹ i j) x := by
  have hd3 (a b : Fin 3 → Fin 4) : ContDiffAt ℝ ∞ (fun q=>((M q).submatrix a b).det) x := by
    simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
    repeat' first | exact hm _ _ | apply ContDiffAt.add | apply ContDiffAt.sub | apply ContDiffAt.mul | apply ContDiffAt.neg
  have hd : ContDiffAt ℝ ∞ (fun q=>(M q).det) x := by
    simp only [Matrix.det_succ_row_zero (n:=3)]
    apply ContDiffAt.sum
    intro n _
    exact (contDiffAt_const.mul (hm _ _)).mul (hd3 _ _)
  change ContDiffAt ℝ ∞ (fun q=>(M q)⁻¹ i j) x
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact (hd.inv hdet).mul (contDiffAt_const.mul (hd3 _ _))

theorem rayInverse_smooth {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun q=>(rayMatrix ax c s q)⁻¹ i j) 0 :=
  matrixInverse_smoothAt (rayMatrix_smooth h ax) (rayMatrix_unit h ax).ne_zero i j

theorem rayRiemann_smooth {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    ContDiffAt ℝ ∞ (fun q=>rayRiemann ax c s q i j k l) 0 := by
  unfold rayRiemann
  refine (rayPrincipal_smooth h ax _ _ _ _).add (ContDiffAt.sum fun a _=>ContDiffAt.sum fun b _=>?_)
  exact (rayInverse_smooth h ax a b).mul (((rayGamma_smooth h ax _ _ _).mul
    (rayGamma_smooth h ax _ _ _)).sub ((rayGamma_smooth h ax _ _ _).mul (rayGamma_smooth h ax _ _ _)))

def rayRiemannSeries {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) : PowerSeries ℝ :=
  taylor ⟨fun q=>rayRiemann ax c s q i j k l,rayRiemann_smooth h ax i j k l⟩

theorem coeff_rayRiemannSeries {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) (n : ℕ) :
    PowerSeries.coeff n (rayRiemannSeries h ax i j k l) = coeffAt n (fun q=>rayRiemann ax c s q i j k l) :=
  taylor_coeff _ _

end Petersen.Certificate.BackgroundJets
