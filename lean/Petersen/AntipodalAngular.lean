import Petersen.CenteredCoordinates
import Petersen.AngularChartConnection
import Petersen.LinearCoordinates
import Petersen.Antipodal
import Petersen.NormalizedABRegularity

/-! # Antipodal symmetry of the two-channel curvature on arbitrary plane graphs -/

noncomputable section
namespace Petersen.Antipodal
open AngularChart Background FlatCoordinates Matrix Perturbation Filter Topology
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total

/-- A first-sphere antipode reverses its signed latitude and preserves both
longitude increments and the second-sphere latitude. -/
def flipHeight : E₂ ≃L[ℝ] E₂ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x=>WithLp.toLp 2 ![-x 0,x 1]
    invFun := fun x=>WithLp.toLp 2 ![-x 0,x 1]
    left_inv := by intro x; ext i; fin_cases i <;> simp
    right_inv := by intro x; ext i; fin_cases i <;> simp
    map_add' := by intro a b; ext i; fin_cases i <;> simp [PiLp.add_apply,add_comm]
    map_smul' := by intro a b; ext i; fin_cases i <;> simp [PiLp.smul_apply] }

@[simp] theorem flipHeight_zero (x : E₂) : flipHeight x 0= -x 0 := rfl
@[simp] theorem flipHeight_one (x : E₂) : flipHeight x 1=x 1 := rfl
@[simp] theorem flipHeight_twice (x : E₂) : flipHeight (flipHeight x)=x := by ext i; fin_cases i <;> simp
@[simp] theorem norm_flipHeight (x : E₂) : ‖flipHeight x‖=‖x‖ := by simp [EuclideanSpace.norm_eq,Fin.sum_univ_two]

def flipCoords := (ContinuousLinearEquiv.refl ℝ E₂).prodCongr flipHeight
theorem flipCoords_apply (x : E₄) : flipCoords x=(x.1,flipHeight x.2) := rfl

theorem flip_param (p : T) (w : Vec) (x : E₄) :
    param (flipFirst p) w (flipCoords x)=flipFirst (param p w x) := by
  apply Prod.ext
  · simp only [param,flipCoords_apply,fst_flip,flipHeight_zero,sphereVector,circle,Real.cos_neg,Real.sin_neg,
      map_neg,smul_neg,neg_smul,← neg_add]
  · simp [param,flipCoords_apply]

theorem flip_param_derivative (p : T) (w : Vec) (x u : E₄) :
    fderiv ℝ (param (flipFirst p) w) (flipCoords x) (flipCoords u)=flipFirst (fderiv ℝ (param p w) x u) := by
  let L := flipFirst.toContinuousLinearMap
  have he : param (flipFirst p) w ∘ flipCoords = L ∘ param p w := funext (flip_param p w)
  have hd := congrArg (fun f : E₄ → T => fderiv ℝ f x) he
  dsimp only at hd
  rw [fderiv_comp x ((param_smooth _ _).differentiable (by simp) _) flipCoords.differentiableAt,
    fderiv_comp x L.differentiableAt ((param_smooth _ _).differentiable (by simp) _),L.fderiv,flipCoords.fderiv] at hd
  exact congrArg (fun J : E₄ →L[ℝ] T => J u) hd

def abChartField (p : T) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) : MetricField := fun x=>
  (abForm (param p w x) ht w A B q).bilinearComp (fderiv ℝ (param p w) x) (fderiv ℝ (param p w) x)

theorem abChartField_pull (p : T) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) :
    ChartCurvature.pull flipCoords (abChartField (flipFirst p) ht w A B q)=tensor (abChartField p ht w (-A) B q) := by
  funext x U V
  simp only [ChartCurvature.pull,abChartField,tensor,flipCoords.fderiv,ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearEquiv.coe_coe,flip_param,flip_param_derivative,abForm_flip]

theorem abChartField_smoothAt (p : T) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) (x : E₄)
    (hd : (abVertical (param p w x) ht w A B q).det≠0) : ContDiffAt ℝ ∞ (abChartField p ht w A B q) x := by
  let P := param p w
  let D := fderiv ℝ P
  let F := fun y=>abForm (P y) ht w A B q
  have hc : Continuous (fun y=>(abVertical (P y) ht w A B q).det) := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j=>(abVertical_smooth ht w A B (param_smooth p w).contMDiff contMDiff_const i j).continuous
  obtain ⟨F',hF',he⟩ := RotationExpansion.smooth_extension F x <|
    (hc.continuousAt.eventually_ne hd).mono fun y hy=>contMDiffAt_iff_contDiffAt.mp
      (abForm_smoothAt ht w A B (param_smooth p w).contMDiff contMDiff_const y hy)
  have hG : ContDiff ℝ ∞ (fun y=>(F' y).bilinearComp (D y) (D y)) := by
    apply (contDiff_clm_apply_iff (𝕜:=ℝ)).mpr; intro u
    apply (contDiff_clm_apply_iff (𝕜:=ℝ)).mpr; intro v
    have hD (a : E₄) := ((param_smooth p w).fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=a))
    exact (hF'.clm_apply (hD u)).clm_apply (hD v)
  exact hG.contDiffAt.congr_of_eventuallyEq <| he.symm.mono fun y hy=>congrArg (fun f : T →L[ℝ] T →L[ℝ] ℝ=>f.bilinearComp (D y) (D y)) hy

/-- The ordered parallel frame (K_b,-J_b) of equation (2.4), expressed in
the two sphere longitudes. -/
def longitudeX : E₂ := WithLp.toLp 2 ![1,1]
def longitudeY : E₂ := WithLp.toLp 2 ![-1,1]

/-- Curvature on the graph of an arbitrary normal tilt of the angular plane
in the paper's unnormalized basis. -/
def abGraph (p : T) {t : ℝ} (ht : 0<t) (w : Vec) (A B q : ℝ) (v : E₂×E₂) : ℝ :=
  coordinateCurvature (tensor (abChartField p ht w A B q)) 0
    (longitudeX,v.1) (longitudeY,v.2)

def flipGraph (v : E₂×E₂) : E₂×E₂ := (flipHeight v.1,flipHeight v.2)
@[simp] theorem flipGraph_twice (v : E₂×E₂) : flipGraph (flipGraph v)=v := by simp [flipGraph]
@[simp] theorem norm_flipGraph (v : E₂×E₂) : ‖flipGraph v‖=‖v‖ := by simp [flipGraph,Prod.norm_def]

theorem equatorial_flip {p : T} {w : Vec} (hp : Equatorial p w) : Equatorial (flipFirst p) w := by
  exact ⟨hp.axis_unit,by simpa [neg_dotProduct,dotProduct_neg] using hp.first_unit,
    hp.second_unit,by simp [neg_dotProduct,hp.first_perp],hp.second_perp⟩

theorem abGraph_flip {p : T} {w : Vec} (hp : Equatorial p w) {t : ℝ} (ht : 0<t) (A B : ℝ) :
    ∀ᶠ q in 𝓝 (0:ℝ), ∀ v, abGraph (flipFirst p) ht w A B q (flipGraph v)=abGraph p ht w (-A) B q v := by
  have hn := eventually_ab_det ht (sphereParam (equatorial_flip hp) 0) w A B
  simp only [sphereParam_ambient] at hn
  filter_upwards [hn] with q hq v
  let G := abChartField (flipFirst p) ht w A B q
  have hd : DifferentiableAt ℝ G 0 := (abChartField_smoothAt _ ht _ A B q 0 hq).differentiableAt (by simp)
  have hh := LinearCoordinates.curvature_pull_zero flipCoords hd
    ((longitudeX,v.1):E₄) ((longitudeY,v.2):E₄)
  rw [show ChartCurvature.pull flipCoords G=tensor (abChartField p ht w (-A) B q) from abChartField_pull p ht w A B q] at hh
  exact hh.symm

end Petersen.Antipodal
