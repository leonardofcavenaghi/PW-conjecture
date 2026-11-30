import Petersen.DiagonalAxisGraphFamily
import Petersen.ReflectedMinimum

/-! # Polarization of the genuine minimizing curvature on each torus -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart FlatCoordinates Filter Topology Metric
open scoped Matrix ContDiff
local notation "T" => Background.Total

def minimum (p : T) (b : Vec) {t : ℝ} (ht : 0<t) (W : Axes) (r q : ℝ) :=
  sInf (graph p b ht W q '' closedBall 0 r)
def secondMinimum (p : T) (b : Vec) {t : ℝ} (ht : 0<t) (W : Axes) (r : ℝ) :=
  iteratedDeriv 2 (minimum p b ht W r) 0/2

private theorem ray_tends (W : Axes) : Tendsto (fun q : ℝ=>q • W) (𝓝 0) (𝓝 0) := by
  simpa using (continuous_id.smul (continuous_const (y:=W))).tendsto (0:ℝ)

theorem minimum_eq {p : T} {b : Vec} {t : ℝ} {ht : 0<t} {W : Axes} {r q : ℝ} {v : E₄}
    (hv : v∈closedBall 0 r) (hm : IsMinOn (graph p b ht W q) (closedBall 0 r) v) :
    minimum p b ht W r q=graph p b ht W q v := by
  apply IsLeast.csInf_eq
  exact ⟨⟨v,hv,rfl⟩,fun y ⟨x,hx,hy⟩=>hy ▸ hm hx⟩

theorem minimum_reflect {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) (W : Axes) (r : ℝ) :
    minimum p b ht (flipAxes b W) r =ᶠ[𝓝 0] minimum p b ht W r := by
  filter_upwards [eventually_positive ht W] with q hq
  apply congrArg sInf
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨-v,by simpa using hv,graph_reflect hp ht W hq v⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨-v,by simpa using hv,by simpa only [neg_neg] using (graph_reflect hp ht W hq (-v)).symm⟩

/-- The two background hypotheses of normal minimization, stated solely
in terms of the Cheeger metric's angular graph. -/
structure BackgroundGrowth (p : T) (b : Vec) (t : ℝ) : Prop where
  strict : ∀ᶠ v in 𝓝 (0:E₄), v≠0 → normalGraph (metricField p b t) 0 longitudeX longitudeY 0 <
    normalGraph (metricField p b t) 0 longitudeX longitudeY v
  quadratic : ∀ v : E₄,v≠0 → ∃ c > 0,∀ᶠ q in 𝓝 (0:ℝ),c*q^2 ≤
    normalGraph (metricField p b t) 0 longitudeX longitudeY (q • v) - normalGraph (metricField p b t) 0 longitudeX longitudeY 0

/-- One bilinear form computes every second reduced coefficient, including
the mixed independent-axis directions. Its diagonal vanishes identically
on the two perpendicular-axis test channels and is invariant by reflection. -/
theorem reduced_bilinear {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t)
    (hgrowth : BackgroundGrowth p b t) : ∃ r : ℝ,0<r ∧ ∃ L : Axes →ₗ[ℝ] Axes →ₗ[ℝ] ℝ,
      (∀ W,secondMinimum p b ht W r=L W W) ∧ (∀ W,L (evenAxes b W) (evenAxes b W)=0) ∧
      ∀ W,L (flipAxes b W) (flipAxes b W)=L W W := by
  apply ReflectedMinimum.bilinear_of_rays (K:=graph p b ht) _ _ _ (evenAxes b) (flipAxes b)
      (even_graph_flat_stationary hp ht)
      (fun W=>(eventually_positive ht W).mono fun _ hq=>graph_reflect hp ht W hq)
  · obtain ⟨u,hu,he⟩ := graph_family hp ht
    refine ⟨u,hu,fun W=>?_⟩
    filter_upwards [(ray_tends W).eventually he] with q hq v
    rw [hq,graph,graph,field_scale]
  · simpa only [graph,←field_scale p b ht (0:Axes) 0,zero_smul,field_zero hp ht] using hgrowth.strict
  · simpa only [graph,←field_scale p b ht (0:Axes) 0,zero_smul,field_zero hp ht] using hgrowth.quadratic

private theorem axes_split (b : Vec) (W : Axes) : evenAxes b W+oddAxes b W=W ∧ evenAxes b W-oddAxes b W=flipAxes b W := by
  constructor <;> apply Prod.ext <;> simp only [evenAxes,oddAxes,flipAxes,Reflection.reflect_apply,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,sub_add_cancel,two_mul,add_smul] <;> abel

theorem bilinear_reduction {b : Vec} (L : Axes →ₗ[ℝ] Axes →ₗ[ℝ] ℝ)
    (hE : ∀ W,L (evenAxes b W) (evenAxes b W)=0)
    (hR : ∀ W,L (flipAxes b W) (flipAxes b W)=L W W) (W : Axes) :
    L W W=L (oddAxes b W) (oddAxes b W) := by
  let E := evenAxes b W
  let O := oddAxes b W
  have hs := axes_split b W
  have he : L (E-O) (E-O)=L (E+O) (E+O) :=
    (congrArg (fun z=>L z z) hs.2).trans ((hR W).trans (congrArg (fun z=>L z z) hs.1).symm)
  calc L W W = L (E+O) (E+O) := (congrArg (fun z=>L z z) hs.1).symm
       _ = L O O := by
         simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at he ⊢
         linarith only [he,show L E E=0 from hE W]

def normalizedSecond (p : T) (b : Vec) {t : ℝ} (ht : 0<t) (r A B : ℝ) :=
  secondMinimum p b ht (A • b,B • b) r

/-- Equation (5.5) for the actual original two-channel metric: only the two
axis components normal to the torus enter. The three displayed coefficients
are measured on the normalized Schur family's genuine plane minima. -/
theorem projected_quadratic {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t)
    (hgrowth : BackgroundGrowth p b t) : ∃ r : ℝ,0<r ∧ ∀ W : Axes,
      let x := b ⬝ᵥ W.1
      let y := b ⬝ᵥ W.2
      let F := normalizedSecond p b ht r
      secondMinimum p b ht W r=x^2*F 1 0+y^2*F 0 1+2*x*y*((F 1 1-F (-1) 1)/4) := by
  obtain ⟨r,hr,L,hQ,hE,hR⟩:=reduced_bilinear hp ht hgrowth
  refine ⟨r,hr,fun W=>?_⟩
  let U : Axes := (b,0)
  let V : Axes := (0,b)
  have split (a c : ℝ) : ((a • b,c • b):Axes)=a • U+c • V := by simp [U,V]
  dsimp only
  rw [hQ,bilinear_reduction L hE hR,oddAxes,split]
  simp only [normalizedSecond,hQ]
  simp_rw [split]
  simp only [one_smul,zero_smul,zero_add,add_zero,neg_smul,
    map_add,map_smul,map_neg,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.neg_apply,smul_eq_mul]
  ring

end Petersen.DiagonalAxes
