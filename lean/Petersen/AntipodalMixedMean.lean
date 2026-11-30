import Petersen.AntipodalAngular
import Petersen.CoefficientIntegrals

/-! # Vanishing of the antipodal mixed reduced curvature mean in Lemma 5.2 -/

noncomputable section
namespace Petersen.Antipodal
open Background Perturbation Matrix Filter Topology Metric Set
open scoped ContDiff Matrix

/-- An equatorial pair with oriented longitude difference δ. -/
def phasePair (δ : ℝ) : Background.Total := (![Real.cos δ,-Real.sin δ,0],ex)

theorem phasePair_equatorial (δ : ℝ) : Equatorial (phasePair δ) ez := by
  constructor <;> simp [phasePair,ex,ez,dotProduct,Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq δ]

theorem phasePair_half_turn (δ : ℝ) : phasePair (δ+Real.pi)=flipFirst (phasePair δ) := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp [phasePair,Real.cos_add_pi,Real.sin_add_pi]
  · rfl

/-- Lowest graph curvature on the indicated fixed-base-point slice. -/
def graphMinimum (p : Background.Total) {t : ℝ} (ht : 0<t) (w : Vec) (A B r q : ℝ) : ℝ :=
  sInf (abGraph p ht w A B q '' closedBall 0 r)

theorem graphMinimum_eq {p : Background.Total} {t : ℝ} {ht : 0<t} {w : Vec} {A B r q : ℝ} {v : E₂×E₂}
    (hv : v∈closedBall 0 r) (hm : IsMinOn (abGraph p ht w A B q) (closedBall 0 r) v) :
    graphMinimum p ht w A B r q=abGraph p ht w A B q v := by
  apply IsLeast.csInf_eq
  exact ⟨⟨v,hv,rfl⟩,fun y ⟨x,hx,hy⟩=>hy ▸ hm hx⟩

theorem graphMinimum_flip {p : Background.Total} {w : Vec} (hp : Equatorial p w) {t : ℝ}
    (ht : 0<t) (A B r : ℝ) :
    graphMinimum (flipFirst p) ht w A B r =ᶠ[𝓝 0] graphMinimum p ht w (-A) B r := by
  filter_upwards [abGraph_flip hp ht A B] with q hq
  apply congrArg sInf
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨flipGraph v,by simpa only [mem_closedBall,dist_zero_right,norm_flipGraph] using hv,?_⟩
    simpa only [flipGraph_twice] using (hq (flipGraph v)).symm
  · rintro ⟨v,hv,rfl⟩
    exact ⟨flipGraph v,by simpa only [mem_closedBall,dist_zero_right,norm_flipGraph] using hv,hq v⟩

/-- The second Taylor coefficient of the minimum itself, in the ordered
angular basis (K_b,-J_b). -/
def phaseQuadratic {t : ℝ} (ht : 0<t) (A B r δ : ℝ) : ℝ :=
  iteratedDeriv 2 (graphMinimum (phasePair δ) ht ez A B r) 0/2

theorem phaseQuadratic_flip {t : ℝ} (ht : 0<t) (A B r δ : ℝ) :
    phaseQuadratic ht A B r (δ+Real.pi)=phaseQuadratic ht (-A) B r δ := by
  unfold phaseQuadratic
  rw [phasePair_half_turn,(graphMinimum_flip (phasePair_equatorial δ) ht A B r).iteratedDeriv_eq 2]

/-- The bilinear polarization of the actual two-channel quadratic graph
coefficients. The radius can be any common graph neighborhood. -/
def mixedPhase {t : ℝ} (ht : 0<t) (r δ : ℝ) : ℝ :=
  (phaseQuadratic ht 1 1 r δ-phaseQuadratic ht (-1) 1 r δ)/4

theorem mixedPhase_half_turn {t : ℝ} (ht : 0<t) (r δ : ℝ) :
    mixedPhase ht r (δ+Real.pi)= -mixedPhase ht r δ := by
  simp only [mixedPhase,phaseQuadratic_flip,neg_neg]
  ring

theorem mixedPhase_mean_zero {t : ℝ} (ht : 0<t) (r : ℝ) :
    Coefficients.angularMean (mixedPhase ht r)=0 :=
  Coefficients.angularMean_eq_zero_of_half_turn (mixedPhase_half_turn ht r)

end Petersen.Antipodal
