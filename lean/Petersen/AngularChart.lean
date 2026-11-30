import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Petersen.Reflection
import Petersen.CertificateSphereFrame
import Petersen.SmoothBackground
import Petersen.FlatCoordinates

/-! # Angular coordinates adapted to the two equators -/

noncomputable section
open Matrix Real Manifold
open scoped ContDiff Matrix
namespace Petersen.AngularChart
open Background FlatCoordinates
local notation "V" => Background.Vec
local notation "T" => Background.Total

def circle (p b : V) (θ : ℝ) : V := cos θ • p + sin θ • (b ⨯₃ p)

def sphereVector (p b : V) (θ h : ℝ) : V := cos h • circle p b θ + sin h • b

def param (p : T) (b : V) (x : E₄) : T :=
  (sphereVector p.1 b (x.1 0) (x.2 0),sphereVector p.2 b (x.1 1) (x.2 1))

private theorem circle_unit {p b : V} (hp : p ⬝ᵥ p = 1) (hb : b ⬝ᵥ b = 1)
    (ho : p ⬝ᵥ b = 0) (θ : ℝ) : circle p b θ ⬝ᵥ circle p b θ = 1 := by
  have hcross : (b ⨯₃ p) ⬝ᵥ (b ⨯₃ p) = 1 := by rw [cross_dot_cross,hp,hb,ho,dotProduct_comm b,ho]; norm_num
  simp [circle,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,hcross,hp,dotProduct_comm (b ⨯₃ p) p]
  nlinarith [sin_sq_add_cos_sq θ]

private theorem circle_perp {p b : V} (ho : p ⬝ᵥ b = 0) (θ : ℝ) : circle p b θ ⬝ᵥ b = 0 := by
  simp [circle,add_dotProduct,smul_dotProduct,ho,dotProduct_comm (b ⨯₃ p) b]

theorem sphereVector_unit {p b : V} (hp : p ⬝ᵥ p = 1) (hb : b ⬝ᵥ b = 1)
    (ho : p ⬝ᵥ b = 0) (θ h : ℝ) : sphereVector p b θ h ⬝ᵥ sphereVector p b θ h = 1 := by
  simp [sphereVector,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,circle_unit hp hb ho,
    circle_perp ho,dotProduct_comm b (circle p b θ),hb]
  nlinarith [sin_sq_add_cos_sq h]

@[simp] theorem sphereVector_zero (p b : V) (θ : ℝ) : sphereVector p b θ 0 = circle p b θ := by simp [sphereVector]

theorem equatorial_param {p : T} {b : V} (h : Equatorial p b) (θ : E₂) :
    Equatorial (param p b (θ,0)) b := by
  simpa [param] using (show Equatorial (circle p.1 b (θ 0),circle p.2 b (θ 1)) b from
    ⟨h.axis_unit,circle_unit h.first_unit h.axis_unit h.first_perp _,circle_unit h.second_unit h.axis_unit h.second_perp _,
      circle_perp h.first_perp _,circle_perp h.second_perp _⟩)

private def angle (i : Fin 2) : E₄ →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ E₂ E₂)
private def latitude (i : Fin 2) : E₄ →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ E₂ E₂)

private theorem component_smooth (p b : V) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : E₄ => sphereVector p b (x.1 i) (x.2 i)) := by
  let θ := angle i
  let h := latitude i
  exact ((Real.contDiff_cos.comp h.contDiff).smul
    (((Real.contDiff_cos.comp θ.contDiff).smul contDiff_const).add
      ((Real.contDiff_sin.comp θ.contDiff).smul contDiff_const))).add
    ((Real.contDiff_sin.comp h.contDiff).smul contDiff_const)

theorem param_smooth (p : T) (b : V) : ContDiff ℝ ∞ (param p b) :=
  (component_smooth p.1 b 0).prodMk (component_smooth p.2 b 1)

/-- The parametrization takes values in the actual sphere product. -/
def sphereParam {p : T} {b : V} (h : Equatorial p b) (x : E₄) : Petersen.Total :=
  (Certificate.BackgroundJets.sphereOfCoords (param p b x).1 (sphereVector_unit h.first_unit h.axis_unit h.first_perp _ _),
   Certificate.BackgroundJets.sphereOfCoords (param p b x).2 (sphereVector_unit h.second_unit h.axis_unit h.second_perp _ _))

@[simp] theorem sphereParam_ambient {p : T} {b : V} (h : Equatorial p b) (x : E₄) :
    Cheeger.ambientPoint (sphereParam h x) = param p b x :=
  Prod.ext (Cheeger.coords.apply_symm_apply _) (Cheeger.coords.apply_symm_apply _)

theorem sphereParam_smooth {p : T} {b : V} (h : Equatorial p b) : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ (sphereParam h) := by
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have hc (v : V) (i : Fin 2) := Cheeger.coords.symm.toContinuousLinearMap.contMDiff.comp
    (component_smooth v b i).contMDiff
  exact ((hc p.1 0).codRestrict_sphere (n := 2) fun x => (sphereParam h x).1.property).prodMk
    ((hc p.2 1).codRestrict_sphere (n := 2) fun x => (sphereParam h x).2.property)

/-- Reflection negates both latitudes. The angular plane is its fixed coordinate subspace. -/
def reflectCoords : E₄ →L[ℝ] E₄ :=
  (ContinuousLinearMap.fst ℝ E₂ E₂).prod (-(ContinuousLinearMap.snd ℝ E₂ E₂))

theorem reflectCoords_apply (x : E₄) : reflectCoords x = (x.1,-x.2) := rfl

theorem fixed_iff (x : E₄) : x ∈ fixed reflectCoords ↔ x.2 = 0 := by
  rw [mem_fixed,reflectCoords_apply]
  constructor
  · intro he
    have hn := congrArg Prod.snd he
    ext i
    have h := congrArg (fun v : E₂ => v i) hn
    change -x.2 i = x.2 i at h
    change x.2 i = 0
    linarith
  · intro h; exact Prod.ext rfl (by simp [h])

private theorem reflect_component {p b : V} (hb : b ⬝ᵥ b = 1) (ho : p ⬝ᵥ b = 0) (θ h : ℝ) :
    sphereVector p b θ (-h) = Reflection.reflect b (sphereVector p b θ h) := by
  have hc : Reflection.reflect b (circle p b θ) = circle p b θ := by
    simp [Reflection.reflect_apply,dotProduct_comm b,circle_perp ho]
  have hneg : Reflection.reflect b b = -b := by simp [Reflection.reflect_apply,hb,two_smul]
  simp [sphereVector,map_add,map_smul,hc,hneg]

theorem reflection_param {p : T} {b : V} (h : Equatorial p b) (x : E₄) :
    param p b (reflectCoords x) = Reflection.both b (param p b x) :=
  Prod.ext (reflect_component h.axis_unit h.first_perp _ _) (reflect_component h.axis_unit h.second_perp _ _)

end Petersen.AngularChart
