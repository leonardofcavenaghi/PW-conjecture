import Petersen.DiagonalAxisEvenRestriction
import Petersen.AntipodalAngular
import Petersen.EvenGraphMinimum

/-! # Actual curvature and minimizing-plane symmetry of the diagonal-axis family -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal Reflection AngularChart FlatCoordinates Filter Topology
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total

def field (p : T) (b : Vec) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) : MetricField := fun x=>
  (form (param p b x) ht W q).bilinearComp (fderiv ℝ (param p b) x) (fderiv ℝ (param p b) x)

def Positive {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) :=
  ∀ p : Petersen.Total,Schur.StrictlyPositive (vertical (Cheeger.ambientPoint p).2 (prescribed (Cheeger.ambientPoint p) ht W q))

theorem field_smooth {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) {W : Axes} {q : ℝ}
    (hpos : Positive ht W q) : ContDiff ℝ ∞ (field p b ht W q) := by
  let F := fun x=>form (param p b x) ht W q
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr; intro x
    have hd := (hpos (sphereParam hp x)).isUnit_det.ne_zero
    simp only [sphereParam_ambient] at hd
    exact contMDiffAt_iff_contDiffAt.mp (form_smoothAt ht (param_smooth p b).contMDiff contMDiff_const contMDiff_const x hd)
  apply (contDiff_clm_apply_iff (𝕜:=ℝ)).mpr; intro U
  apply (contDiff_clm_apply_iff (𝕜:=ℝ)).mpr; intro V
  have hd (v : E₄) := ((param_smooth p b).fderiv_right (m:=∞) (by simp)).clm_apply (contDiff_const (c:=v))
  exact (hF.clm_apply (hd U)).clm_apply (hd V)

theorem field_reflect {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) (x u v : E₄) :
    field p b ht W q (reflectCoords x) (reflectCoords u) (reflectCoords v)=field p b ht (flipAxes b W) q x u v := by
  simp only [field,ContinuousLinearMap.bilinearComp_apply,reflection_param hp,reflection_deriv hp,form_reflect hp.axis_unit]

theorem even_parallel {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) (W : Axes) {q : ℝ}
    (hpos : Positive ht (evenAxes b W) q) : ParallelRestriction (fixed reflectCoords) (tensor (field p b ht (evenAxes b W) q)) := by
  rintro ⟨u,v⟩ hu ⟨a,c⟩ ha ⟨z,w⟩ hz
  obtain rfl : v=0 := (fixed_iff _).mp hu
  obtain rfl : c=0 := (fixed_iff _).mp ha
  obtain rfl : w=0 := (fixed_iff _).mp hz
  have he (x : E₂) :
      field p b ht (evenAxes b W) q (x,0) (u,0) (a,0)=metricField p b t (x,0) (u,0) (a,0) := by
    have hc := hpos (sphereParam hp (x,0))
    simp only [sphereParam_ambient] at hc
    rw [field,ContinuousLinearMap.bilinearComp_apply,metricField_apply _ _ ht,angular_differential hp,angular_differential hp]
    exact even_form_angular (equatorial_param hp x) ht W q hc _ _ _ _
  change field p b ht (evenAxes b W) q (z,0) (u,0) (a,0)=field p b ht (evenAxes b W) q ((0:E₂),0) (u,0) (a,0)
  rw [he,he]
  exact parallel_metric hp ht (u,0) ((fixed_iff _).mpr rfl) (a,0) ((fixed_iff _).mpr rfl) (z,0) ((fixed_iff _).mpr rfl)

def graph (p : T) (b : Vec) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) :=
  normalGraph (field p b ht W q) 0 longitudeX longitudeY

theorem graph_reflect {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) (W : Axes) {q : ℝ}
    (hpos : Positive ht W q) (v : E₂×E₂) :
    graph p b ht W q (-v)=graph p b ht (flipAxes b W) q v := by
  let G := field p b ht W q
  have hF : ChartCurvature.pull reflectionEquiv G=tensor (field p b ht (flipAxes b W) q) := by
    funext x a c
    simpa only [ChartCurvature.pull,reflectionEquiv.fderiv] using field_reflect hp ht W q x a c
  have hh := LinearCoordinates.curvature_pull_zero reflectionEquiv ((field_smooth hp ht hpos).differentiable (by simp) 0)
    (longitudeX,v.1) (longitudeY,v.2)
  rw [hF] at hh
  exact hh.symm

theorem even_graph_flat_stationary {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) (W : Axes) :
    ∀ᶠ q in 𝓝 (0:ℝ),graph p b ht (evenAxes b W) q 0=0 ∧
      ∀ v,graph p b ht (evenAxes b W) q (-v)=graph p b ht (evenAxes b W) q v := by
  filter_upwards [eventually_positive ht (evenAxes b W)] with q hq
  have hi := field_reflect hp ht (evenAxes b W) q
  rw [flip_evenAxes hp.axis_unit] at hi
  refine ⟨?_,fun v=>by simpa only [flip_evenAxes hp.axis_unit] using graph_reflect hp ht (evenAxes b W) hq v⟩
  apply curvature_zero (G:=field p b ht (evenAxes b W) q) _ (fun z=>by simp [reflectCoords_apply])
    hi (even_parallel hp ht W hq) ((fixed_iff _).mpr rfl) ((fixed_iff _).mpr rfl) ((fixed_iff _).mpr rfl)
  exact fun u v=>((field_smooth hp ht hq).clm_apply (contDiff_const (c:=u))).clm_apply (contDiff_const (c:=v))

end Petersen.DiagonalAxes
