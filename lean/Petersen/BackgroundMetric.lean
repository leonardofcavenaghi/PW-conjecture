import Petersen.Background
import Petersen.Statement
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # The Cheeger pairing on the tangent bundle

The differential of the actual sphere inclusion identifies mathlib's tangent
space with the ambient orthogonal plane. This identification relates the
ambient formulas of Section 2 to the manifold first projection.
-/

noncomputable section
namespace Petersen.Cheeger

open Manifold Bundle Matrix
open scoped Matrix ContDiff RealInnerProductSpace EuclideanSpace

abbrev E₃ := EuclideanSpace ℝ (Fin 3)

def coords : E₃ ≃L[ℝ] Background.Vec := PiLp.continuousLinearEquiv 2 ℝ _

def point (p : Sphere₂) : Background.Vec := coords p.val

def sphereDifferential (p : Sphere₂) : TangentSpace (𝓡 2) p →L[ℝ] Background.Vec :=
  coords.toContinuousLinearMap.comp (mfderiv (𝓡 2) 𝓘(ℝ,E₃) (Subtype.val : Sphere₂ → E₃) p)

theorem inner_coords (x y : E₃) : inner ℝ x y = coords x ⬝ᵥ coords y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [coords, PiLp.coe_continuousLinearEquiv]

theorem point_unit (p : Sphere₂) : point p ⬝ᵥ point p = 1 := by
  change coords p.val ⬝ᵥ coords p.val = 1
  rw [← inner_coords, real_inner_self_eq_norm_sq]
  have h : ‖p.val‖ = 1 := by simp
  rw [h, one_pow]

theorem sphereDifferential_injective (p : Sphere₂) : Function.Injective (sphereDifferential p) :=
  coords.injective.comp (mfderiv_coe_sphere_injective p)

theorem mem_range_sphereDifferential (p : Sphere₂) (v : Background.Vec) :
    v ∈ (sphereDifferential p).range ↔ point p ⬝ᵥ v = 0 := by
  have hr := range_mfderiv_coe_sphere (n := 2) p
  let d := mfderiv (𝓡 2) 𝓘(ℝ,E₃) (Subtype.val : Sphere₂ → E₃) p
  change (∃ u, coords (d u) = v) ↔ _
  have hr' : (∃ u, d u = coords.symm v) ↔ inner ℝ p.val (coords.symm v) = 0 := by
    change coords.symm v ∈ (mfderiv (𝓡 2) 𝓘(ℝ,E₃) (Subtype.val : Sphere₂ → E₃) p).range ↔ _
    rw [hr]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ) (u := p.val) (v := coords.symm v)
  rw [inner_coords, coords.apply_symm_apply] at hr'
  apply Iff.trans _ hr'
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, coords.injective (by simpa using hu)⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, by rw [hu, coords.apply_symm_apply]⟩

def ambientPoint (p : Total) : Background.Total := (point p.1, point p.2)
def ambientD (p : Total) : TangentSpace totalModel p →L[ℝ] Background.Total :=
  (sphereDifferential p.1).prodMap (sphereDifferential p.2)

theorem ambientD_tangent (p : Total) (v : TangentSpace totalModel p) :
    Background.tangent (ambientPoint p) (ambientD p v) :=
  ⟨(mem_range_sphereDifferential _ _).mp ⟨v.1, rfl⟩,
   (mem_range_sphereDifferential _ _).mp ⟨v.2, rfl⟩⟩

theorem ambientD_injective (p : Total) : Function.Injective (ambientD p) :=
  fun _ _ h => Prod.ext (sphereDifferential_injective p.1 (congrArg Prod.fst h))
    (sphereDifferential_injective p.2 (congrArg Prod.snd h))

theorem ambientD_range (p : Total) (v : Background.Total) :
    v ∈ (ambientD p).range ↔ Background.tangent (ambientPoint p) v := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ambientD_tangent p u
  · intro hv
    obtain ⟨x, hx⟩ := (mem_range_sphereDifferential _ _).mpr hv.1
    obtain ⟨y, hy⟩ := (mem_range_sphereDifferential _ _).mpr hv.2
    exact ⟨(x, y), Prod.ext hx hy⟩

def totalPair {t : ℝ} (ht : 0 < t) (p : Total) (v w : TangentSpace totalModel p) : ℝ :=
  Background.metric (ambientPoint p) ht (ambientD p v) (ambientD p w)

def basePair (t : ℝ) (p : Sphere₂) (v w : TangentSpace (𝓡 2) p) : ℝ :=
  ((sphereDifferential p v) ⬝ᵥ sphereDifferential p w) / (2*(1+t))

theorem totalPair_pos {t : ℝ} (ht : 0 < t) (p : Total)
    (v : TangentSpace totalModel p) (hv : v ≠ 0) : 0 < totalPair ht p v v :=
  Background.metric_positive _ ht _ fun h => hv (ambientD_injective p (h.trans (map_zero _).symm))

theorem horizontal_iff {t : ℝ} (ht : 0 < t) (p : Total) (v : TangentSpace totalModel p) :
    (∀ w, projDifferential p w = 0 → totalPair ht p v w = 0) ↔
      ambientD p v = Background.lift (ambientPoint p) t (sphereDifferential p.1 v.1) := by
  change _ ↔ ambientD p v = Background.lift (ambientPoint p) t (ambientD p v).1
  rw [← Background.horizontal_iff _ ht (point_unit p.1) _ (ambientD_tangent p v)]
  constructor
  · intro h z hz
    obtain ⟨w, hw⟩ := (mem_range_sphereDifferential p.2 z).mpr hz
    have he : ambientD p (0, w) = (0, z) := Prod.ext (sphereDifferential p.1).map_zero hw
    simpa only [totalPair, he] using h (0, w) (projDifferential_apply p (0, w))
  · intro h w hw
    have hz : w.1 = 0 := (projDifferential_apply p w).symm.trans hw
    have he : ambientD p w = (0, sphereDifferential p.2 w.2) :=
      Prod.ext (by change sphereDifferential p.1 w.1 = 0; rw [hz]; exact (sphereDifferential p.1).map_zero) rfl
    simpa only [totalPair, he] using h _ (ambientD_tangent p w).2

/-- If the smooth metrics are realized by the prescribed pointwise pairings,
the resulting manifold submersion is exactly the projection in Theorem 1.1. -/
theorem projection_of_pairings {t : ℝ} (ht : 0 < t) (g : TotalMetric) (b : BaseMetric)
    (hg : ∀ p v w, g.inner p v w = totalPair ht p v w)
    (hb : ∀ p v w, b.inner p v w = basePair t p v w) : ProjectionSubmersion g b := by
  intro p
  refine ⟨projDifferential_surjective p, ?_⟩
  intro x y hx hy
  have hor (v : TangentSpace totalModel p) (h : Horizontal g p v) :=
    (horizontal_iff ht p v).mp (fun w hw => (hg p v w).symm.trans (h w hw))
  rw [hg, hb, projDifferential_apply, projDifferential_apply, totalPair, hor x hx, hor y hy]
  exact Background.lift_isometry (ambientPoint p) ht (point_unit p.1) _ _ (ambientD_tangent p x).1

end Petersen.Cheeger
