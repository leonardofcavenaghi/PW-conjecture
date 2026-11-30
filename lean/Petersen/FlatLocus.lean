import Petersen.ZeroPlanes
import Petersen.BackgroundMetric
import Petersen.Perturbation
import Petersen.Reduction

/-! # The compact family of background flat planes and the function ρ -/

noncomputable section
open Matrix Set Filter Topology
open scoped Matrix
namespace Petersen.FlatLocus

/-- A base point and a choice of unit normal to its common equator. -/
def flags : Set (Total × Sphere₂) := {q |
  inner ℝ q.1.1.val q.2.val = 0 ∧ inner ℝ q.1.2.val q.2.val = 0}

abbrev Flag := ↥flags

instance : CompactSpace Flag := by
  have h₁ : Continuous (fun q : Total × Sphere₂ => inner ℝ q.1.1.val q.2.val) := by fun_prop
  have h₂ : Continuous (fun q : Total × Sphere₂ => inner ℝ q.1.2.val q.2.val) := by fun_prop
  exact isCompact_iff_compactSpace.mp ((isClosed_eq h₁ continuous_const).inter
    (isClosed_eq h₂ continuous_const)).isCompact

def base (q : Flag) := q.val.1
def axis (q : Flag) := Cheeger.point q.val.2

theorem equatorial (q : Flag) : Background.Equatorial (Cheeger.ambientPoint (base q)) (axis q) := by
  refine ⟨Cheeger.point_unit _,Cheeger.point_unit _,Cheeger.point_unit _,?_,?_⟩
  · simpa [Cheeger.ambientPoint,base,axis,Cheeger.point,Cheeger.coords,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm] using q.property.1
  · simpa [Cheeger.ambientPoint,base,axis,Cheeger.point,Cheeger.coords,EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm] using q.property.2

def plane (q : Flag) := Background.angularPlane (Cheeger.ambientPoint (base q)) (axis q)

/-- Quotienting by equality of the actual base point and its angular plane
forgets exactly the sign of the axis, including at the two diagonals. -/
def samePlane : Setoid Flag := Setoid.ker fun q => (base q,plane q)

theorem samePlane_iff {q r : Flag} :
    samePlane.r q r ↔ base q = base r ∧ (axis q = axis r ∨ axis q = -axis r) := by
  change (base q,plane q) = (base r,plane r) ↔ _
  rw [Prod.mk.injEq]
  apply and_congr_right
  intro hb
  have hr := equatorial r
  rw [← hb] at hr
  simpa only [plane,← hb] using Background.angularPlane_eq_iff (equatorial q) hr

abbrev Z := Quotient samePlane

def flagRho (q : Flag) : ℝ := 1 - axis q 2 ^ 2

def rho : Z → ℝ := Quotient.lift flagRho (by
  intro q r h
  obtain he | he := (samePlane_iff.mp h).2 <;> simp [flagRho,he])

theorem rho_continuous : Continuous rho := by
  unfold rho
  apply Continuous.quotient_lift
  unfold flagRho axis Cheeger.point
  fun_prop

theorem rho_components (q : Flag) :
    rho ⟦q⟧ = axis q 0 ^ 2 + axis q 1 ^ 2 := by
  change 1-axis q 2^2 = _
  have h := (equatorial q).axis_unit
  simp only [dotProduct,Fin.sum_univ_three] at h
  nlinarith

theorem rho_nonneg (z : Z) : 0 ≤ rho z := by
  induction z using Quotient.inductionOn with
  | _ q => rw [rho_components]; positivity

theorem rho_zero_iff (q : Flag) : rho ⟦q⟧ = 0 ↔
    axis q = Perturbation.ez ∨ axis q = -Perturbation.ez := by
  constructor
  · intro h
    rw [rho_components] at h
    have hx : axis q 0 = 0 := by nlinarith [sq_nonneg (axis q 1),sq_nonneg (axis q 0)]
    have hy : axis q 1 = 0 := by nlinarith [sq_nonneg (axis q 1),sq_nonneg (axis q 0)]
    have hz := (equatorial q).axis_unit
    simp only [dotProduct,Fin.sum_univ_three,hx,hy,zero_mul,zero_add] at hz
    rcases mul_eq_zero.mp (show (axis q 2 - 1)*(axis q 2 + 1) = 0 by nlinarith) with hp | hn
    · left; ext i; fin_cases i <;> simp [hx,hy,sub_eq_zero.mp hp,Perturbation.ez]
    · right; ext i; fin_cases i <;> simp [hx,hy,show axis q 2 = -1 by linarith,Perturbation.ez]
  · rintro (h|h) <;> change 1-axis q 2^2=0 <;> simp [h,Perturbation.ez]

/-- Proposition 4.1 on the compact quotient of actual equatorial flags. -/
theorem positive_on_flat_locus {Q C : Z → ℝ} (hQ : Continuous Q) (hC : Continuous C)
    {ε K : ℝ} (hε : 0 < ε) (hbound : ∀ z, ε * rho z ≤ Q z)
    (hAxis : ∀ q : Flag, axis q = Perturbation.ez ∨ axis q = -Perturbation.ez → 0 < C ⟦q⟧)
    {u : ℝ → Z → ℝ}
    (ht : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z, s^2 * Q z + s^3 * C z - K*s^4 ≤ u s z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z, 0 < u s z := by
  apply reduced_positive hQ hC (fun z => (mul_nonneg hε.le (rho_nonneg z)).trans (hbound z)) _ ht
  rintro z hz
  induction z using Quotient.inductionOn with
  | _ q =>
    apply hAxis q ((rho_zero_iff q).mp _)
    have hq := hbound ⟦q⟧
    rw [hz] at hq
    exact le_antisymm (nonpos_of_mul_nonpos_right hq hε) (rho_nonneg _)

end Petersen.FlatLocus
