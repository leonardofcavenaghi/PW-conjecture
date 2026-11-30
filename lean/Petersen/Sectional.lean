import Petersen.Statement
import Petersen.Reduction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Tactic.FieldSimp

/-! # Sectional curvature and the conclusion of Section 8 -/

noncomputable section
open Filter Set Topology Manifold
namespace Petersen

theorem chartMetric_center (g : TotalMetric) (p : Total) (X Y : E₄) :
    chartMetric g p (extChartAt totalModel p p) X Y = g.inner p X Y := by
  have hr : Set.range totalModel = Set.univ := by
    rw [ModelWithCorners.range_prod]; simp
  have hd := mfderivWithin_range_extChartAt_symm (I := totalModel) (x := p)
  rw [hr, mfderivWithin_univ] at hd
  dsimp only [chartMetric]
  rw [hd]
  exact congrArg (fun q : Total => g.inner q X Y) (extChartAt_to_inv (I := totalModel) p)

/-- Independent coordinate vectors representing a two-plane at a point. -/
structure PlaneFrame where
  p : Total
  X : E₄
  Y : E₄
  independent : LinearIndependent ℝ ![X, Y]

def areaSq (g : TotalMetric) (v : PlaneFrame) : ℝ :=
  g.inner v.p v.X v.X * g.inner v.p v.Y v.Y - g.inner v.p v.X v.Y ^ 2

theorem areaSq_pos (g : TotalMetric) (v : PlaneFrame) : 0 < areaSq g v := by
  let X : TangentSpace totalModel v.p := v.X
  let Y : TangentSpace totalModel v.p := v.Y
  have hind : LinearIndependent ℝ ![X, Y] := v.independent
  obtain ⟨hy, hxy⟩ := linearIndependent_fin2.mp hind
  have hp : 0 < g.inner v.p Y Y := g.pos _ _ hy
  let r := g.inner v.p X Y / g.inner v.p Y Y
  have hn : X - r • Y ≠ 0 := fun h => hxy r (sub_eq_zero.mp h).symm
  have hz := g.pos v.p _ hn
  simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, g.symm v.p Y X] at hz
  change 0 < g.inner v.p X X * g.inner v.p Y Y - g.inner v.p X Y ^ 2
  have hr : r * g.inner v.p Y Y = g.inner v.p X Y := div_mul_cancel₀ _ hp.ne'
  calc
    0 < ((g.inner v.p X X - r * g.inner v.p X Y) -
        r * (g.inner v.p X Y - r * g.inner v.p Y Y)) * g.inner v.p Y Y := by
      apply mul_pos _ hp
      linarith only [hz]
    _ = _ := by rw [hr]; linear_combination -(g.inner v.p X Y) * hr

def sectional (g : TotalMetric) (v : PlaneFrame) : ℝ :=
  curvatureNumerator g v.p v.X v.Y / areaSq g v

theorem sectional_positive_iff (g : TotalMetric) :
    PositiveSectionalCurvature g ↔ ∀ v, 0 < sectional g v := by
  constructor
  · intro h v
    exact div_pos (h v.p v.X v.Y v.independent) (areaSq_pos g v)
  · intro h p X Y hXY
    let v : PlaneFrame := ⟨p, X, Y, hXY⟩
    exact (div_pos_iff_of_pos_right (areaSq_pos g v)).mp (h v)

/-- Proposition 4.1 applied to a family of actual sphere metrics. The
hypotheses are the estimates that must be established for the geometric
construction. They include the uniform Taylor estimate at the slice minima
and positivity on the complement of the tubular neighborhood. -/
theorem main_of_curvature_estimates {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (g : ℝ → TotalMetric) (b : ℝ → BaseMetric) (tube : Set PlaneFrame)
    (m : ℝ → Z → ℝ) (Q C : Z → ℝ) (K : ℝ)
    (hQ : Continuous Q) (hC : Continuous C)
    (hQ₀ : ∀ z, 0 ≤ Q z) (hC₀ : ∀ z, Q z = 0 → 0 < C z)
    (hTaylor : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z, s^2 * Q z + s^3 * C z - K * s^4 ≤ m s z)
    (hmin : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ v ∈ tube, ∃ z, m s z ≤ sectional (g s) v)
    (hout : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ v ∉ tube, 0 < sectional (g s) v)
    (hproj : ∀ᶠ s in 𝓝[>] (0 : ℝ), ProjectionSubmersion (g s) (b s)) :
    ProposedMainTheorem := by
  have hm := reduced_positive hQ hC hQ₀ hC₀ hTaylor
  obtain ⟨s, hs, hsub⟩ := ((positive_of_slice_minima hm hmin hout).and hproj).exists
  exact ⟨g s, b s, (sectional_positive_iff _).mpr hs, hsub⟩

end Petersen
