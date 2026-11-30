import Petersen.AngularChart
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The parallel torus frame in the Cheeger metric -/

noncomputable section
open Matrix Real Manifold Filter Topology
open scoped ContDiff Matrix
namespace Petersen.AngularChart
open Background FlatCoordinates
local notation "V" => Background.Vec
local notation "T" => Background.Total

private theorem circle_deriv {p b : V} (hb : b ⬝ᵥ b = 1) (ho : p ⬝ᵥ b = 0) (θ : ℝ) :
    HasDerivAt (circle p b) (b ⨯₃ circle p b θ) θ := by
  have h := ((Real.hasDerivAt_cos θ).smul_const p).add ((Real.hasDerivAt_sin θ).smul_const (b ⨯₃ p))
  simpa [circle,map_add,map_smul,cross_cross_eq_smul_sub_smul',hb,ho,dotProduct_comm b p,add_comm] using h

theorem angular_differential {p : T} {b : V} (hp : Equatorial p b) (z u : E₂) :
    fderiv ℝ (param p b) (z,0) (u,0) = angular (param p b (z,0)) b (u 0) (u 1) := by
  have line : HasDerivAt (fun s : ℝ => (z,0) + s • ((u,0) : E₄)) (u,0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ((u,0):E₄)).const_add ((z,0):E₄)
  have h := ((param_smooth p b).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 line
  have hd (v : V) (hv : v ⬝ᵥ b = 0) (i : Fin 2) :
      HasDerivAt (fun s : ℝ => circle v b (z i+s*u i)) (u i • (b ⨯₃ circle v b (z i))) 0 := by
    have he : HasDerivAt (fun s : ℝ => z i+s*u i) (u i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (u i)).const_add (z i)
    simpa [Function.comp_def] using (circle_deriv hp.axis_unit hv (z i+0*u i)).scomp 0 he
  have hc : HasDerivAt (param p b ∘ fun s : ℝ => (z,0) + s • ((u,0) : E₄))
      (angular (param p b (z,0)) b (u 0) (u 1)) 0 := by
    have he : (param p b ∘ fun s : ℝ => (z,0) + s • ((u,0) : E₄)) =
        fun s => (circle p.1 b (z 0+s*u 0),circle p.2 b (z 1+s*u 1)) := by
      funext s
      simp [param,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [he]
    simpa [angular,param] using (hd p.1 hp.first_perp 0).prodMk (hd p.2 hp.second_perp 1)
  simpa using h.unique hc

def metricField (p : T) (b : V) (t : ℝ) : MetricField := fun x =>
  (Cheeger.ambientForm t (param p b x)).bilinearComp (fderiv ℝ (param p b) x) (fderiv ℝ (param p b) x)

theorem metricField_smooth (p : T) (b : V) {t : ℝ} (ht : 0<t) : ContDiff ℝ ∞ (metricField p b t) := by
  apply (contDiff_clm_apply_iff (𝕜 := ℝ)).mpr; intro a
  apply (contDiff_clm_apply_iff (𝕜 := ℝ)).mpr; intro c
  have hD (u : E₄) := ((param_smooth p b).fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c:=u))
  exact (((contMDiff_iff_contDiff.mp (Cheeger.ambientForm_smooth ht)).comp (param_smooth p b)).clm_apply (hD a)).clm_apply (hD c)

theorem metricField_apply (p : T) (b : V) {t : ℝ} (ht : 0<t) (z X Y : E₄) :
    metricField p b t z X Y = metric (param p b z) ht (fderiv ℝ (param p b) z X) (fderiv ℝ (param p b) z Y) :=
  Cheeger.ambientForm_apply ht _ _ _

theorem reflection_deriv {p : T} {b : V} (h : Equatorial p b) (x u : E₄) :
    fderiv ℝ (param p b) (reflectCoords x) (reflectCoords u) = Reflection.both b (fderiv ℝ (param p b) x u) := by
  let R := (Reflection.both b).toContinuousLinearMap
  have he : param p b ∘ reflectCoords = R ∘ param p b := funext (reflection_param h)
  have hd := congrArg (fun f : E₄ → T => fderiv ℝ f x) he
  dsimp only at hd
  rw [fderiv_comp x ((param_smooth p b).differentiable (by simp) _) reflectCoords.differentiableAt,
    fderiv_comp x R.differentiableAt ((param_smooth p b).differentiable (by simp) _), R.fderiv,reflectCoords.fderiv] at hd
  exact congrArg (fun J : E₄ →L[ℝ] T => J u) hd

theorem reflection_metric {p : T} {b : V} (h : Equatorial p b) {t : ℝ} (ht : 0<t) (z X Y : E₄) :
    metricField p b t (reflectCoords z) (reflectCoords X) (reflectCoords Y) = metricField p b t z X Y := by
  simp only [metricField_apply _ _ ht,reflection_param h,reflection_deriv h,Reflection.metric_reflect h.axis_unit _ _ _ ht]

theorem parallel_metric {p : T} {b : V} (h : Equatorial p b) {t : ℝ} (ht : 0<t) :
    ParallelRestriction (fixed reflectCoords) (tensor (metricField p b t)) := by
  rintro ⟨u,v⟩ hu ⟨a,c⟩ ha ⟨z,w⟩ hz
  obtain rfl : v = 0 := (fixed_iff _).1 hu
  obtain rfl : c = 0 := (fixed_iff _).1 ha
  obtain rfl : w = 0 := (fixed_iff _).1 hz
  change metricField p b t (z,0) (u,0) (a,0) = metricField p b t (0,0) (u,0) (a,0)
  simp only [metricField_apply _ _ ht,angular_differential h,angular_metric (equatorial_param h _) ht]

/-- All Christoffel symbols with two angular arguments vanish on the torus
in its genuine angular parametrization, at every positive Cheeger time. -/
theorem parallel_frame {p : T} {b : V} (h : Equatorial p b) {t : ℝ} (ht : 0<t) {z X Y : E₄}
    (hz : z ∈ fixed reflectCoords) (hX : X ∈ fixed reflectCoords) (hY : Y ∈ fixed reflectCoords) (N : E₄) :
    christoffel (tensor (metricField p b t)) z X Y N = 0 := by
  have hs : SmoothComponents (tensor (metricField p b t)) := fun _ _ =>
    ((metricField_smooth p b ht).clm_apply contDiff_const).clm_apply contDiff_const
  exact christoffel_zero hs (fun w => by simp [reflectCoords_apply]) (reflection_metric h ht)
    (parallel_metric h ht) hz hX hY N

end Petersen.AngularChart
