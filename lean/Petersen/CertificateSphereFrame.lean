import Petersen.CertificateMetricRay
import Petersen.BackgroundMetric

/-! # The normalized columns as genuine sphere tangent vectors -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Matrix Jet₂ Filter Topology
open scoped Matrix

def sphereOfCoords (v : Background.Vec) (h : v ⬝ᵥ v=1) : Sphere₂ :=
  ⟨Cheeger.coords.symm v, by
    change dist (Cheeger.coords.symm v) 0=1
    rw [dist_zero_right]
    have hh := Cheeger.inner_coords (Cheeger.coords.symm v) (Cheeger.coords.symm v)
    rw [Cheeger.coords.apply_symm_apply,real_inner_self_eq_norm_sq,h] at hh
    nlinarith [norm_nonneg (Cheeger.coords.symm v)]⟩

@[simp] theorem sphereOfCoords_point (v : Background.Vec) (h : v ⬝ᵥ v=1) :
    Cheeger.point (sphereOfCoords v h)=v := Cheeger.coords.apply_symm_apply _

theorem sample_columns_tangent (c s u v t : ℝ) (hc : c^2+s^2=1) :
    (sample c s u v t).p ⬝ᵥ (sample c s u v t).dU=0 ∧
    (sample c s u v t).p ⬝ᵥ (sample c s u v t).dV=0 := by
  have hpos : 0<1+(t*u)^2+(t*v)^2 := by positivity
  have hr := Real.sq_sqrt hpos.le
  have hrpos := Real.sqrt_pos.mpr hpos
  have hv : 1+(t*v)^2+(t*u)^2=1+(t*u)^2+(t*v)^2 := by ring
  have hd (p a b x y : ℝ) : deriv (fun q=>chartComponent p a b q y) x =
      a/Real.sqrt (1+x^2+y^2)-(p+x*a+y*b)*x/(Real.sqrt (1+x^2+y^2))^3 :=
    (chart_derivative p a b x y).deriv
  simp only [sample,Matrix.vec3_dotProduct,hd]
  simp [chartComponent,hv]
  constructor <;> field_simp <;> grind

/-- The genuine tangent vector whose image by the sphere embedding is the
given orthogonal ambient vector. -/
def sphereTangent (p : Sphere₂) (v : Background.Vec) (h : Cheeger.point p ⬝ᵥ v=0) : E₂ :=
  ((Cheeger.mem_range_sphereDifferential p v).mpr h).choose

@[simp] theorem sphereTangent_spec (p : Sphere₂) (v : Background.Vec) (h : Cheeger.point p ⬝ᵥ v=0) :
    Cheeger.sphereDifferential p (sphereTangent p v h) = v :=
  ((Cheeger.mem_range_sphereDifferential p v).mpr h).choose_spec

def samplePoint {c s : ℝ} (hc : c^2+s^2=1) (u v t : ℝ) : Sphere₂ :=
  sphereOfCoords (sample c s u v t).p (sample_unit _ _ _ _ _ hc)

def sampleTangentFrame {c s : ℝ} (hc : c^2+s^2=1) (u v t : ℝ) : Fin 2 → E₂ :=
  let a := sample c s u v t
  let p := samplePoint hc u v t
  ![sphereTangent p a.dU (by simpa [p,samplePoint,a] using (sample_columns_tangent _ _ u v t hc).1),
    sphereTangent p a.dV (by simpa [p,samplePoint,a] using (sample_columns_tangent _ _ u v t hc).2)]

theorem sampleTangentFrame_spec {c s : ℝ} (hc : c^2+s^2=1) (u v t : ℝ) (i : Fin 2) :
    Cheeger.sphereDifferential (samplePoint hc u v t) (sampleTangentFrame hc u v t i) =
      ![(sample c s u v t).dU,(sample c s u v t).dV] i := by
  fin_cases i <;> simp [sampleTangentFrame]

end Petersen.Certificate.BackgroundJets
