import Petersen.HorizontalAxisRotation
import Petersen.HorizontalAxisChart
import Petersen.CoefficientIntegrals
import Petersen.IntrinsicAxisCurvatureY

/-! # Actual angular curvature transported to the horizontal-axis family -/

noncomputable section
namespace Petersen.HorizontalAxis
open Certificate.BackgroundJets Background BackgroundCurvature Perturbation MetricFamily GaugeComparison Manifold Real Matrix
open scoped Matrix ContDiff
local notation "T" => Background.Total

/-- Simultaneous shifting of the two longitudes and of the horizontal
axis gives the same coordinate metric at every spatial chart point. -/
theorem chart_rotate {t : ℝ} (ht : 0<t) (r : E₄ → Petersen.Total) (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r)
    (θ c : ℝ) (w : Vec) :
    parameterSlice (chart ht (totalMap (longitude θ) ∘ r)) (c,rotate θ w) = parameterSlice (chart ht r) (c,w) := by
  let R := longitude θ
  let P := Cheeger.ambientPoint ∘ r
  have hP : ContDiff ℝ ∞ P := contMDiff_iff_contDiff.mp (Cheeger.ambientPoint_smooth.comp hr)
  have hR : Cheeger.ambientPoint ∘ (totalMap R ∘ r) = both θ ∘ P := funext fun x => ambient_totalMap R (r x)
  funext x X Y
  have hd := fderiv_comp x ((both θ).differentiableAt (x:=P x)) (hP.differentiable (by simp) x)
  rw [ContinuousLinearMap.fderiv] at hd
  change form (Cheeger.ambientPoint (totalMap R (r x))) ht c (rotate θ w) 1
    (fderiv ℝ (Cheeger.ambientPoint ∘ (totalMap R ∘ r)) x X) (fderiv ℝ (Cheeger.ambientPoint ∘ (totalMap R ∘ r)) x Y) = _
  rw [hR,hd,ambient_totalMap]
  exact form_rotate θ (P x) ht c w 1 _ _

theorem inverse_axis (θ : ℝ) : rotate (-θ) ex= cos θ • ex + (-sin θ) • ey := by
  rw [rotate_ex]
  ext i; fin_cases i <;> simp [ex,ey]

/-- In coordinates centered at an arbitrary torus phase, the fixed physical
axis becomes its inverse rotation in the reference chart. This is an exact
identity of the full graph at every parameter and every plane. -/
theorem graph_phase {t : ℝ} (ht : 0<t) (r : E₄ → Petersen.Total) (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r)
    (θ c d q : ℝ) (x U V : E₄) :
    coordinateCurvature (parameterSlice (chart ht (totalMap (longitude θ) ∘ r)) (q*c,q • (d • ex))) x U V =
    coordinateCurvature (parameterSlice (chart ht r) (q*c,q • (d • (cos θ • ex+(-sin θ) • ey)))) x U V := by
  have he := chart_rotate ht r hr θ (q*c) (q • (d • (rotate (-θ) ex)))
  simp only [map_smul,rotate_inverse] at he
  rw [he,inverse_axis]

/-- The preceding identity computes genuine curvature of the prescribed
smooth submersion metric when its Schur data are positive. -/
theorem intrinsic_phase {t : ℝ} (ht : 0<t) (r : E₄ → Petersen.Total) (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r)
    (θ c d q : ℝ) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    (hχ : ∀ p, (f p).chi=0) (hp : FamilyPositive ht ⟨0,0,c,d⟩ f q) (x U V : E₄)
    (hi : (mfderiv 𝓘(ℝ,E₄) totalModel r x).IsInvertible) :
    let R := longitude θ
    let J := mfderiv 𝓘(ℝ,E₄) totalModel r x
    curvatureNumerator (smoothTotal ht ⟨0,0,c,d⟩ f q hf hp) (totalMap R (r x))
      (tangentChange R (r x) (J U)) (tangentChange R (r x) (J V)) =
    coordinateCurvature (parameterSlice (chart ht r) (q*c,q • (d • (cos θ • ex+(-sin θ) • ey)))) x U V := by
  let R := longitude θ
  have hr' := (orthogonal_smooth R).comp hr
  have hd := mfderiv_comp x ((orthogonal_smooth R).mdifferentiable (by simp) (r x)) (hr.mdifferentiable (by simp) x)
  rw [orthogonal_differential] at hd
  have hi' : (mfderiv 𝓘(ℝ,E₄) totalModel (totalMap R ∘ r) x).IsInvertible := by
    rw [hd]
    exact (show (tangentChange R (r x)).toContinuousLinearMap.IsInvertible from ⟨_,rfl⟩).comp hi
  have he := graph_phase ht r hr θ c d q x U V
  rw [chart_ex ht c d q _ hr' hf hχ hp,intrinsic_in_param _ hr' x hi',hd] at he
  exact he

/-- The phase variable is precisely the simultaneous translation on the
equatorial torus with physical longitudes θ and θ+δ. -/
theorem center_phase (θ δ : ℝ) :
    both θ (Certificate.CheegerCurvature.center (cos δ) (sin δ)) =
      (![cos θ,sin θ,0],![cos (θ+δ),sin (θ+δ),0]) := by
  apply Prod.ext
  · exact rotate_ex θ
  · change rotate θ ![cos δ,sin δ,0]=_
    simp [rotate_apply,Real.cos_add,Real.sin_add]

/-- The certificate's y-axis chart is the longitude rotation by -π/2. -/
theorem quarter_phase : longitude (-π/2)=Certificate.BackgroundJets.quarterIsometry := by
  apply LinearIsometryEquiv.ext
  intro x
  apply Cheeger.coords.injective
  have he := rotate_apply (-π/2) (Cheeger.coords x)
  have h₁ : rotate (-π/2) (Cheeger.coords x) = Cheeger.coords (longitude (-π/2) x) := by
    change Cheeger.coords (longitude (-π/2) (Cheeger.coords.symm (Cheeger.coords x)))=_
    rw [Cheeger.coords.symm_apply_apply]
  rw [h₁] at he
  rw [he]
  change _=Cheeger.coords (Cheeger.coords.symm (Certificate.BackgroundJets.quarterTurn (Cheeger.coords x)))
  rw [Cheeger.coords.apply_symm_apply,Certificate.BackgroundJets.quarterTurn_apply]
  simp [neg_div,Real.cos_neg,Real.sin_neg]

/-- Phase averaging of any horizontal quadratic coefficient gives exactly
half the sum of its two axial test values, without a mixed-term assumption. -/
theorem angularMean_axis (B : Vec →ₗ[ℝ] Vec →ₗ[ℝ] ℝ) :
    Coefficients.angularMean (fun θ => B (rotate (-θ) ex) (rotate (-θ) ex))=(B ex ex+B ey ey)/2 := by
  let v := -(B ex ey+B ey ex)/2
  have he (θ : ℝ) : B (rotate (-θ) ex) (rotate (-θ) ex) =
      B ex ex*cos θ^2+2*v*sin θ*cos θ+B ey ey*sin θ^2 := by
    rw [inverse_axis]
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    dsimp [v]
    ring
  simp_rw [he]
  exact Coefficients.angularMean_quadratic_form _ _ _

end Petersen.HorizontalAxis
