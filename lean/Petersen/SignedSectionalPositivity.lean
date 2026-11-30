import Petersen.ReducedFirstVariation
import Petersen.SectionalMinimumGerm
import Petersen.TimedPhaseProfile

/-! # Positive curvature for either sign of the reduced cubic coefficient -/

noncomputable section
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice Filter Topology Metric
open scoped ContDiff

/-- Reversing the deformation parameter preserves the same local minimizing planes. -/
def SectionalMinimum.reverse {t c s : ℝ} {ht : 0<t} {g : ℝ → TotalMetric} {S : Orthogonal}
    (M : SectionalMinimum ht g S c s) : SectionalMinimum ht (fun q => g (-q)) S c s := by
  let P (a : ℝ × SliceFlags) := (-a.1,a.2)
  have hp : ContDiff ℝ ∞ P := contDiff_fst.neg.prodMk contDiff_snd
  have h0 : P (0,centralFlag c s)=(0,centralFlag c s) := by simp [P]
  refine ⟨M.value ∘ P,M.optimizer ∘ P,M.radius,M.radius_pos,?_,?_,?_,?_⟩
  · exact (congrArg M.optimizer h0).trans M.optimizer_at_center
  · exact (h0.symm ▸ M.value_smooth).comp _ hp.contDiffAt
  · exact (h0.symm ▸ M.optimizer_smooth).comp _ hp.contDiffAt
  · exact (h0 ▸ hp.continuous.tendsto _).eventually M.realizes

theorem SectionalMinimum.reverse_jet {t c s : ℝ} {ht : 0<t} {g : ℝ → TotalMetric} {S : Orthogonal}
    (M : SectionalMinimum ht g S c s) (n : ℕ) (k : SliceFlags) :
    partialTime n M.reverse.value (0,k)=(-1:ℝ)^n*partialTime n M.value (0,k) := by
  change iteratedDeriv n (fun q => M.value (-q,k)) 0=_
  simpa only [neg_zero,smul_eq_mul] using iteratedDeriv_comp_neg n (fun q => M.value (q,k)) 0

/-- A common nonzero cubic coefficient on the quadratic zero set suffices
for the main theorem. A negative coefficient selects the negative-parameter
side of the very same submersion family. -/
theorem positive_of_nonzero_cubic {t : ℝ} (ht : 0<t) {g : ℝ → TotalMetric} {b : ℝ → BaseMetric}
    (hg : ChartsRegular g) (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hsub : ∀ q,ProjectionSubmersion (g q) (b q)) {μ : ℝ} (hμ : μ≠0)
    (hj : ∀ (F : Axes), 0≤F.b ⬝ᵥ north → ∀ (c s : ℝ) (h : c^2+s^2=1) (M : SectionalMinimum ht g F.rotation c s),
      (∀ᶠ k in 𝓝 (centralFlag c s), k∈validFlags → partialTime 1 M.value (0,k)=0 ∧ 0≤partialTime 2 M.value (0,k)) ∧
      (partialTime 2 M.value (0,centralFlag c s)=0 → partialTime 3 M.value (0,centralFlag c s)=μ)) :
    ProposedMainTheorem := by
  rcases lt_or_gt_of_ne hμ with hn | hp
  · let G := fun q : ℝ => g (-q)
    have hG : ChartsRegular G := chartsRegular_comp hg contDiff_id.neg
    have hG₀ : ∀ p X Y, (G 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y := by simpa [G] using hbg
    have H := positive_of_sectional_jets_hemisphere ht hG hG₀ (fun F hnorth c s h => by
      let M := sectionalMinimum ht hg hbg F.rotation h
      let N := sectionalMinimum ht hG hG₀ F.rotation h
      obtain ⟨h₁₂,h₃⟩ := hj F hnorth c s h M
      have e := N.jet_germ M.reverse (Eventually.of_forall fun _ _ _ _ => rfl)
      have e₀ := e.self_of_nhds ⟨originAxes,rfl,rfl,h⟩
      have eqn (k : SliceFlags) (he : (fun q => N.value (q,k)) =ᶠ[𝓝 0] fun q => M.reverse.value (q,k)) (n : ℕ) :
          partialTime n N.value (0,k)=(-1:ℝ)^n*partialTime n M.value (0,k) :=
        (he.iteratedDeriv_eq n).trans (M.reverse_jet n k)
      constructor
      · filter_upwards [e,h₁₂] with k he hk hv
        obtain ⟨h₁,h₂⟩ := hk hv
        change partialTime 1 N.value (0,k)=0 ∧ 0 ≤ partialTime 2 N.value (0,k)
        rw [eqn k (he hv) 1,eqn k (he hv) 2,h₁]
        simpa using h₂
      · have he₂ := eqn _ e₀ 2
        have he₃ := eqn _ e₀ 3
        norm_num at he₂ he₃
        change partialTime 2 N.value _ = 0 → 0 < partialTime 3 N.value _
        intro hz
        rw [he₃,h₃ (he₂ ▸ hz)]
        exact neg_pos.mpr hn)
    obtain ⟨q,hq⟩ := H.exists
    exact ⟨g (-q),b (-q),hq,hsub (-q)⟩
  · have H := positive_of_sectional_jets_hemisphere ht hg hbg (fun F hnorth c s h => by
      obtain ⟨h₁₂,h₃⟩ := hj F hnorth c s h (sectionalMinimum ht hg hbg F.rotation h)
      exact ⟨h₁₂,fun hz => (h₃ hz).symm ▸ hp⟩)
    obtain ⟨q,hq⟩ := H.exists
    exact ⟨g q,b q,hq,hsub q⟩

end Petersen.CompactPlanes
