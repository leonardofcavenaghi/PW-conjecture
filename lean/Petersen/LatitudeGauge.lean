import Petersen.LatitudeHessian
import Petersen.SmoothImplicitGerm
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Choosing a transverse slice for an actual nearby tangent plane

The common equator is allowed to move. A scalar implicit equation chooses
its normal so that the first graph vector has no first-factor latitude and
no second-factor longitude. Its derivative at the central flag is one for
every relative phase, including both diagonal configurations.
-/

noncomputable section
open Filter Topology Matrix
open scoped Matrix ContDiff
namespace Petersen.Background.LatitudeSlice
abbrev FrameData := Total × Total × Total

def north : Vec := ![0,0,1]
private def along : Vec := ![0,1,0]

/-- Project the trial axis onto the tangent space to the first sphere. -/
def trialAxis (p : Total) (t : ℝ) : Vec :=
  let v := north + t • along
  v - (v ⬝ᵥ p.1) • p.1

private theorem trialAxis_perp {p : Total} (h : lengthSq p.1 = 1) (t : ℝ) :
    trialAxis p t ⬝ᵥ p.1 = 0 := by
  simp [trialAxis,sub_dotProduct,smul_dotProduct,show p.1 ⬝ᵥ p.1 = 1 from h]

/-- The numerator of the first latitude entry after normalizing the two
basis vectors by the two longitudinal projections. -/
def gaugeResidual (f : FrameData) (b : Vec) : ℝ :=
  let a₂ := b ⨯₃ f.1.2
  (f.2.2.2 ⬝ᵥ a₂) * (b ⬝ᵥ f.2.1.1) - (f.2.1.2 ⬝ᵥ a₂) * (b ⬝ᵥ f.2.2.1)

def centerFrame (c s : ℝ) : FrameData :=
  (point c s 1 0, first c s 1 0 0, second c s 1 0 0 0)

private theorem residual_center {c s : ℝ} (h : c^2+s^2=1) (t : ℝ) :
    gaugeResidual (centerFrame c s) (trialAxis (centerFrame c s).1 t) = t := by
  simp [gaugeResidual,centerFrame,trialAxis,north,along,point,first,second,crossProduct,
    dotProduct,Fin.sum_univ_three]
  linear_combination t*h

private theorem residual_smooth :
    ContDiff ℝ ∞ (fun q : FrameData × ℝ => gaugeResidual q.1 (trialAxis q.1.1 q.2)) := by
  simp [gaugeResidual,trialAxis,dotProduct,Fin.sum_univ_three,crossProduct,north,along,Matrix.vecHead,Matrix.vecTail]
  fun_prop

/-- The scalar gauge exists smoothly near each flat frame, with an axis
perpendicular to the actual first sphere point, even at relative phase zero
or pi. The third conclusion gives its defining equation for nearby frames. -/
theorem nearby_axis_smooth {c s : ℝ} (h : c^2+s^2=1) :
    ∃ θ : FrameData → ℝ, θ (centerFrame c s) = 0 ∧ (∀ᶠ f in 𝓝 (centerFrame c s), ContDiffAt ℝ ∞ θ f) ∧
      (∀ᶠ f in 𝓝 (centerFrame c s), gaugeResidual f (trialAxis f.1 (θ f)) = 0) ∧
      (∀ f, lengthSq f.1.1 = 1 → trialAxis f.1 (θ f) ⬝ᵥ f.1.1 = 0) := by
  let F := fun q : FrameData × ℝ => gaugeResidual q.1 (trialAxis q.1.1 q.2)
  let a := centerFrame c s
  have hc : ContDiffAt ℝ ∞ F (a,0) := residual_smooth.contDiffAt
  have hd := ((hc.differentiableAt (by simp)).hasFDerivAt.comp (0:ℝ)
    (hasFDerivAt_prodMk_right a 0)).fderiv
  have he : F ∘ Prod.mk a = id := funext (residual_center h)
  rw [he,fderiv_id] at hd
  have hi : (fderiv ℝ F (a,0) ∘L ContinuousLinearMap.inr ℝ FrameData ℝ).IsInvertible := by
    rw [← hd]; exact ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn hi,hc.implicitFunction_apply_self hn hi,
    eventually_smooth_implicit residual_smooth (a,0) hi,?_,fun f hf => trialAxis_perp hf _⟩
  exact (hc.eventually_apply_implicitFunction hn hi).mono fun q hq => hq.trans (residual_center h 0)

theorem nearby_axis {c s : ℝ} (h : c^2+s^2=1) :
    ∃ θ : FrameData → ℝ, θ (centerFrame c s) = 0 ∧ ContDiffAt ℝ ∞ θ (centerFrame c s) ∧
      (∀ᶠ f in 𝓝 (centerFrame c s), gaugeResidual f (trialAxis f.1 (θ f)) = 0) ∧
      (∀ f, lengthSq f.1.1 = 1 → trialAxis f.1 (θ f) ⬝ᵥ f.1.1 = 0) := by
  obtain ⟨θ,he,hθ,hh,hp⟩ := nearby_axis_smooth h
  exact ⟨θ,he,hθ.self_of_nhds,hh,hp⟩

/-- Matrix of longitudinal projections of the frame, before dividing by
the lengths of the two longitude vectors. -/
def longitudinalDet (f : FrameData) (a₁ a₂ : Vec) : ℝ :=
  (f.2.1.1 ⬝ᵥ a₁)*(f.2.2.2 ⬝ᵥ a₂) - (f.2.2.1 ⬝ᵥ a₁)*(f.2.1.2 ⬝ᵥ a₂)

def graphFirst (f : FrameData) (a₁ a₂ : Vec) : Total :=
  (longitudinalDet f a₁ a₂)⁻¹ • ((f.2.2.2 ⬝ᵥ a₂) • f.2.1 - (f.2.1.2 ⬝ᵥ a₂) • f.2.2)

def graphSecond (f : FrameData) (a₁ a₂ : Vec) : Total :=
  (longitudinalDet f a₁ a₂)⁻¹ • ((f.2.1.1 ⬝ᵥ a₁) • f.2.2 - (f.2.2.1 ⬝ᵥ a₁) • f.2.1)

theorem graph_coordinates (f : FrameData) (a₁ a₂ : Vec) (hd : longitudinalDet f a₁ a₂ ≠ 0) :
    (graphFirst f a₁ a₂).1 ⬝ᵥ a₁ = 1 ∧ (graphFirst f a₁ a₂).2 ⬝ᵥ a₂ = 0 ∧
    (graphSecond f a₁ a₂).1 ⬝ᵥ a₁ = 0 ∧ (graphSecond f a₁ a₂).2 ⬝ᵥ a₂ = 1 := by
  simp only [graphFirst,graphSecond,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    smul_dotProduct,sub_dotProduct,smul_eq_mul]
  unfold longitudinalDet at *
  field_simp
  grind only

/-- The equation defining the axis precisely kills the remaining first
latitude component, also after rescaling the second longitude vector. -/
theorem graphFirst_latitude (f : FrameData) (b a₁ : Vec) (k : ℝ) (he : gaugeResidual f b = 0) :
    b ⬝ᵥ (graphFirst f a₁ (k • (b ⨯₃ f.1.2))).1 = 0 := by
  simp only [graphFirst,Prod.smul_fst,Prod.fst_sub,dotProduct_smul,dotProduct_sub,smul_eq_mul]
  unfold gaugeResidual at he
  linear_combination ((longitudinalDet f a₁ (k • (b ⨯₃ f.1.2)))⁻¹*k)*he

end Petersen.Background.LatitudeSlice
