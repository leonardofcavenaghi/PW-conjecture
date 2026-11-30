import Petersen.AxisGraphMinimum

/-! # Vanishing of the first curvature derivative at the generic axial minima -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Filter Topology CheegerCurvature
open scoped ContDiff

set_option maxHeartbeats 2500000 in
theorem first_angular_zero {c s z : ℝ} (h : GenericAngle c s z) (C : Channel) (I : Fin 4 → Vec) :
    riemannFirst C c s I 0 2 0 2 = 0 := by
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  have g00 (b) : gamma c s 0 0 b = 0 := gamma_angular h 0 0 b
  have g02 (b) : gamma c s 0 2 b = 0 := gamma_angular h 0 1 b
  have g20 (b) : gamma c s 2 0 b = 0 := gamma_angular h 1 0 b
  have g22 (b) : gamma c s 2 2 b = 0 := gamma_angular h 1 1 b
  simp only [riemannFirst,g00,g02,g20,g22,zero_mul,mul_zero,add_zero,sub_zero,Finset.sum_const_zero]
  cases C <;> simp [firstDD,firstTensor,sphere,basisDir,dot3,cross3,axisCorrection,scalar,reciprocal,
    (show ∀ v w : Jet₂, v+w=v.add w from fun _ _ => rfl),
    (show ∀ v w : Jet₂, v*w=v.mul w from fun _ _ => rfl),
    (show ∀ v w : Jet₂, v-w=v.sub w from fun _ _ => rfl),add,mul,sub,hden]

theorem axialGraph_base {c s : ℝ} (ax : Axis) (q : ℝ) :
    axialGraph ax c s q 0 = rayRiemann ax c s q 0 2 0 2 := by
  simp [axialGraph,rayCurvature,CheegerCurvature.pairs,area,Fin.sum_univ_succ]

/-- Any differentiable graph through the generic angular plane has zero
first curvature derivative. This includes the optimizing graph. -/
theorem axialGraph_first {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis)
    {φ : ℝ → Vec} (hφ : DifferentiableAt ℝ φ 0) (h₀ : φ 0 = 0) :
    deriv (fun q => axialGraph ax c s q (φ q)) 0 = 0 := by
  obtain ⟨u,hu,he⟩ := axialGraph_extension h ax
  have hl (ψ : ℝ → Vec) : (fun t => u (t,ψ t)) =ᶠ[𝓝 0] fun t => axialGraph ax c s t (ψ t) :=
    he.mono fun t ht => ht _
  have hm : IsLocalMin (fun v => u (0,v)) 0 :=
    .of_forall fun v => by
      change u (0,0) ≤ u (0,v)
      rw [he.self_of_nhds,he.self_of_nhds]
      change rayCurvature ax c s 0 ![1,0,0,0] ![0,0,1,0] ≤ _
      rw [graph_background_zero h]
      rcases eq_or_ne v 0 with rfl | hv
      · exact (graph_background_zero h ax).ge
      · exact (graphLower_pos h hv).le.trans (graph_background_lower h ax v)
  have hn (v : Vec) : fderiv ℝ u (0,0) (0,v) = 0 := by
    have hz := normalDifferential_eq hu 0 (0:Vec) |>.trans hm.fderiv_eq_zero
    exact congrArg (fun L : Vec →L[ℝ] ℝ => L v) hz
  have hd (ψ : ℝ → Vec) (hψ : DifferentiableAt ℝ ψ 0) (hz : ψ 0=0) :
      deriv (fun t => u (t,ψ t)) 0 = fderiv ℝ u (0,0) (1,0) := by
    have heq := ((hu.differentiable (by simp) (0,ψ 0)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0:ℝ)).prodMk hψ.hasDerivAt)).deriv
    change deriv (fun t => u (t,ψ t)) 0 = fderiv ℝ u (0,ψ 0) (1,deriv ψ 0) at heq
    rw [heq,hz,show ((1:ℝ),deriv ψ 0) = (1,0)+(0,deriv ψ 0) by simp,map_add,hn,add_zero]
  have hr := rayRiemann_coeff_one h ax 0 2 0 2
  rw [coeff_rayRiemannSeries,coeffAt_one,first_angular_zero h] at hr
  rw [← (hl φ).deriv_eq,hd φ hφ h₀,← hd (fun _ => 0) (differentiableAt_const _) rfl,
    (hl _).deriv_eq]
  simpa only [axialGraph_base] using hr

end Petersen.Certificate.BackgroundJets
