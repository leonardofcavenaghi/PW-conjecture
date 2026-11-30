import Petersen.SingleAxisGauge

/-! # Extending a parallel torus covector with zero latitude components -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen.AngularChart
open AngularVariation Background GaugeComparison FlatCoordinates
local notation "T" => Background.Total
local notation "V" => Background.Vec

def readAngle : E₄ →L[ℝ] Angle :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x : E₄ => (x.1 0,x.1 1)
    map_add' := by intro a b; rfl
    map_smul' := by intro a b; rfl }

theorem angle_reconstruct (x : E₄) : angleInclude (readAngle x) + (0,x.2) = x := by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [angleInclude,angleVector,readAngle]
  · simp [angleInclude]

theorem angle_reconstruct_tangent {x : E₄} (hx : x ∈ fixed reflectCoords) : angleInclude (readAngle x) = x := by
  simpa only [(fixed_iff x).1 hx,show ((0,0) : E₄) = 0 by rfl,add_zero] using angle_reconstruct x

/-- A scalar covector with constant angular entries and zero normal entries
has a smooth ambient primitive to first order along the torus, locally. -/
theorem angular_primitive {P : T} {b : V} (hb : Equatorial P b) (a : Angle →L[ℝ] ℝ) :
    ∃ f : T → ℝ, ContDiff ℝ ∞ f ∧
      (∀ᶠ q in 𝓝 (0:Angle), f (torusPoint P b q) = a q ∧ ∀ z : Angle,
        fderiv ℝ f (torusPoint P b q) (angular (torusPoint P b q) b z.1 z.2) = a z) ∧
      ∃ Ω : Set E₄, IsOpen Ω ∧ (0:E₄) ∈ Ω ∧
        ∀ x ∈ Ω, x ∈ fixed reflectCoords → ∀ U, differentialForm P b f x U = a (readAngle U) := by
  obtain ⟨f,hf,hl,hg⟩ := affine_potential hb (0:ℝ) a
  have ha : ∀ᶠ q in 𝓝 (0:Angle), f (torusPoint P b q) = a q ∧ ∀ z : Angle,
        fderiv ℝ f (torusPoint P b q) (angular (torusPoint P b q) b z.1 z.2) = a z := by
    simpa only [zero_add] using hg
  refine ⟨f,hf,ha,?_⟩
  obtain ⟨O,hO,hsub,ho⟩ := mem_nhds_iff.mp ha
  refine ⟨readAngle ⁻¹' O, hsub.preimage readAngle.continuous,by simpa using ho,?_⟩
  intro x hx hxt U
  let q := readAngle x
  have he : angleInclude q = x := angle_reconstruct_tangent hxt
  have hz := (hO hx).2 (readAngle U)
  have ht (W : Angle) : fderiv ℝ (param P b) (angleInclude q) (angleInclude W) =
      angular (torusPoint P b q) b W.1 W.2 := angular_differential hb (angleVector q) (angleVector W)
  have hv := latitude_differential P b (angleVector q) U.2
  change fderiv ℝ (param P b) (angleInclude q) (0,U.2) = _ at hv
  rw [differentialForm,←he]
  conv_lhs => arg 2; arg 2; rw [←angle_reconstruct U]
  rw [map_add,ht,hv,map_add,hl,add_zero]
  exact hz

end Petersen.AngularChart
