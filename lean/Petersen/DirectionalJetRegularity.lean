import Petersen.AmplitudeJets

/-! # Regularity of directional Taylor coefficients with a moving base point -/

noncomputable section
namespace Petersen.MetricFamily
open Filter Topology
open scoped ContDiff

variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem ray_derivative_at {m : A → V} (n : ℕ) {a : A} (hm : ContDiffAt ℝ n m a) (v : A) :
    iteratedDeriv n (fun q : ℝ => m (a+q • v)) 0 = iteratedFDeriv ℝ n m a (fun _ => v) := by
  have h : ContDiffAt ℝ n (fun x : A => m (a+x)) 0 := by
    apply ContDiffAt.comp (f:=fun x : A => a+x) 0 _ (contDiffAt_const.add contDiffAt_id)
    simpa only [add_zero] using hm
  have e := ray_derivative n h v
  simpa only [iteratedFDeriv_comp_add_left,add_zero] using e

/-- Every directional derivative, computed on the actual line through the
moving point, depends smoothly at the center on that point. -/
theorem directional_jet_smooth {m : A → V} (n : ℕ) {a : A} (hm : ContDiffAt ℝ ∞ m a) (v : A) :
    ContDiffAt ℝ ∞ (fun x : A => iteratedDeriv n (fun q : ℝ => m (x+q • v)) 0) a := by
  have hs := hm.iteratedFDeriv_right (i:=n) (m:=∞) (WithTop.coe_le_coe.mpr (le_top (a:=(⊤:ℕ∞)+n)))
  have hv : ContDiffAt ℝ ∞ (fun x : A => iteratedFDeriv ℝ n m x (fun _ => v)) a :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => A) V (fun _ => v)).contDiff.contDiffAt.comp a hs
  apply hv.congr_of_eventuallyEq
  have hnear : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ n m x := (hm.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(n:ℕ∞))))).eventually (by simp)
  exact hnear.mono fun x hx => ray_derivative_at n hx v

end Petersen.MetricFamily
