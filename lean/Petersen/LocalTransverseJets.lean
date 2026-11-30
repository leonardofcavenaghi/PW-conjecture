import Petersen.TransverseReduction
import Petersen.AmplitudeDeformation
import Petersen.LocalJetPositivity
import Petersen.HessianBound

/-! # Comparing reduced jets using hypotheses only on chart neighborhoods -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem normalDifferential_germ {f g : ℝ × V → ℝ} {p : ℝ × V} (h : f =ᶠ[𝓝 p] g) :
    normalDifferential f =ᶠ[𝓝 p] normalDifferential g :=
  (h.fderiv (𝕜:=ℝ)).mono fun _ he => congrArg (fun L : ℝ × V →L[ℝ] ℝ => L.comp (ContinuousLinearMap.inr ℝ ℝ V)) he

theorem normalHessian_germ {f g : ℝ × V → ℝ} {p : ℝ × V} (h : f =ᶠ[𝓝 p] g) :
    normalHessian f p=normalHessian g p :=
  congrArg (fun L : ℝ × V →L[ℝ] (V →L[ℝ] ℝ) => L.comp (ContinuousLinearMap.inr ℝ ℝ V))
    ((normalDifferential_germ h).fderiv_eq (𝕜:=ℝ))

theorem partialTime_germ {f g : ℝ × V → ℝ} (he : f =ᶠ[𝓝 (0,0)] g) (n : ℕ) :
    ∀ᶠ w in 𝓝 (0:V), partialTime n f (0,w)=partialTime n g (0,w) := by
  have hy : Tendsto (fun w : V => ((0:ℝ),w)) (𝓝 0) (𝓝 (0,0)) := (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [hy.eventually he.eventually_nhds] with w hw
  have hs : Tendsto (fun s : ℝ => (s,w)) (𝓝 0) (𝓝 (0,w)) := (continuous_id.prodMk continuous_const).tendsto _
  have he' : (fun s => f (s,w)) =ᶠ[𝓝 0] (fun s => g (s,w)) := hs.eventually hw
  exact he'.iteratedDeriv_eq n

private theorem parameterDerivative_time {m : ℝ × V → ℝ} (hm : ContDiff ℝ ∞ m) (w : V) :
    parameterDerivative m (0,w)=partialTime 1 m (0,w) := by
  have h := (hm.differentiable (by simp) (0,w)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 w))
  simpa only [partialTime,iteratedDeriv_one,parameterDerivative,Function.comp_def,id_eq] using h.deriv.symm

/-- Localize the stationary transverse-slice theorem to the smooth germs
used by both geometric charts. The cubic conclusion retains the condition
that the quadratic coefficient is critical on the underlying flags. -/
theorem transverse_centered_jets_critical {u : (ℝ × V) × V → ℝ} {K : ℝ × V → V} {L : ℝ × V → ℝ} {φ : ℝ → V}
    (hu : ContDiff ℝ ∞ u) (hK : ContDiff ℝ ∞ K) (hK₀ : K (0,0)=0)
    (hT : (fderiv ℝ K (0,0) ∘L ContinuousLinearMap.inr ℝ ℝ V).IsInvertible)
    (hstat : ∀ᶠ p in 𝓝 ((0:ℝ),(0:V)), normalDifferential u (p,0)=0)
    (hlocal : ∀ᶠ w in 𝓝 0, u ((0,w),0)=0 ∧ partialTime 1 (fun p => u (p,0)) (0,w)=0)
    (hL : (fun p => u (p,K p)) =ᶠ[𝓝 (0,0)] L)
    (hφ : ContDiffAt ℝ 4 φ 0) (hφ₀ : φ 0=0) (hs : ∀ᶠ s in 𝓝 0, normalDifferential L (s,φ s)=0)
    (hH : Function.Injective (normalHessian L (0,0))) :
    let m := fun p => u (p,0)
    let v := fun s => L (s,φ s)
    iteratedDeriv 2 v 0=partialTime 2 m (0,0) ∧
      (fderiv ℝ (fun w => partialTime 2 m (0,w)/2) 0=0 → iteratedDeriv 3 v 0=partialTime 3 m (0,0)) := by
  obtain ⟨σ,hσ,hσe,hσv⟩ := MetricFamily.bounded_parameters hlocal
  have hσ₀ : σ 0=0 := hσe.self_of_nhds
  let U := fun x : (ℝ × V) × V => u ((x.1.1,σ x.1.2),x.2)
  have hU : ContDiff ℝ ∞ U := hu.comp ((contDiff_fst.fst.prodMk (hσ.comp contDiff_fst.snd)).prodMk contDiff_snd)
  let m := fun p : ℝ × V => u (p,0)
  let m' := fun p : ℝ × V => U (p,0)
  have hm' : ContDiff ℝ ∞ m' := hU.comp (contDiff_id.prodMk contDiff_const)
  have hr (n : ℕ) (w : V) : partialTime n m' (0,w)=partialTime n m (0,σ w) := rfl
  have hg : U =ᶠ[𝓝 (((0:ℝ),(0:V)),(0:V))] u := by
    filter_upwards [continuous_fst.snd.continuousAt.tendsto.eventually hσe] with x hx
    simp only [U,show σ x.1.2=x.1.2 from hx,Prod.mk.eta]
  have hUg : normalDifferential U =ᶠ[𝓝 (((0:ℝ),(0:V)),(0:V))] normalDifferential u :=
    (hg.fderiv (𝕜:=ℝ)).mono fun _ he => congrArg (fun A : (ℝ × V) × V →L[ℝ] ℝ => A.comp (ContinuousLinearMap.inr ℝ (ℝ × V) V)) he
  have hzero : Tendsto (fun p : ℝ × V => (p,(0:V))) (𝓝 (0,0)) (𝓝 ((0,0),0)) := (continuous_id.prodMk continuous_const).tendsto _
  let v := fun p : ℝ × V => U ((p.1,p.2),K p)
  have hKt : Tendsto (fun p : ℝ × V => (p,K p)) (𝓝 (0,0)) (𝓝 ((0,0),0)) := by
    simpa only [id_eq,hK₀] using (continuous_id.prodMk hK.continuous).tendsto ((0:ℝ),(0:V))
  have hv' : v =ᶠ[𝓝 (0,0)] fun p => u (p,K p) := hKt.eventually hg
  have hv : v =ᶠ[𝓝 (0,0)] L := hv'.trans hL
  have htφ : Tendsto (fun s : ℝ => (s,φ s)) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [id_eq,hφ₀] using (continuousAt_id.prodMk hφ.continuousAt).tendsto
  have hjet := transverse_slice_coefficients (u:=U) (B:=Prod.snd) (K:=K) hU contDiff_snd hK hK₀ hT
    (by change ∀ᶠ p in 𝓝 ((0:ℝ),(0:V)), normalDifferential U (p,0)=0; filter_upwards [hzero.eventually hUg,hstat] with p he hs; exact he.trans hs)
    (fun w => (hσv w).1)
    (fun w => (parameterDerivative_time hm' w).trans (hr 1 w ▸ (hσv w).2))
    hφ hφ₀ (by filter_upwards [htφ.eventually (normalDifferential_germ hv),hs] with s he hs; exact he.trans hs)
    ((normalHessian_germ hv).symm ▸ hH)
  have hφv : (fun s => v (s,φ s)) =ᶠ[𝓝 0] fun s => L (s,φ s) := htφ.eventually hv
  change iteratedDeriv 2 (fun s => v (s,φ s)) 0 / 2 = partialTime 2 m' (0,0)/2 ∧
    (fderiv ℝ (fun w => partialTime 2 m' (0,w)/2) 0=0 → iteratedDeriv 3 (fun s => v (s,φ s)) 0 / 6 = partialTime 3 m' (0,0)/6) at hjet
  dsimp only
  constructor
  · have he := hjet.1
    rw [hφv.iteratedDeriv_eq 2,hr 2 0,hσ₀] at he
    linarith
  · intro hcrit
    have hQ : (fun w => partialTime 2 m' (0,w)/2) =ᶠ[𝓝 (0:V)] fun w => partialTime 2 m (0,w)/2 :=
      hσe.mono (fun w hw => by change partialTime 2 m' (0,w)/2=_; rw [hr,show σ w=w from hw])
    have he := hjet.2 (hQ.fderiv_eq.trans hcrit)
    rw [hφv.iteratedDeriv_eq 3,hr 3 0,hσ₀] at he
    linarith

end Petersen
