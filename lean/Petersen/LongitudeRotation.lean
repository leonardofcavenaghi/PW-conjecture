import Petersen.AngularGraphMinimum
import Petersen.TwoAxisGauge

/-! # Rotation comparison for the genuine fixed-base longitude minimum -/

noncomputable section
open Filter Topology Matrix Metric Set
open scoped Matrix ContDiff
namespace Petersen.GaugeComparison
open AngularVariation AngularChart FlatCoordinates Background Perturbation RotationExpansion LocalComparison
local notation "T" => Background.Total

/-- The rotated metric has an exact zero minimum in each fixed positive graph ball.
This converts the geometric stationary competitor into the chosen longitude coordinates. -/
theorem longitude_rotation_zero {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    {L : T → Vec} (hL : ContDiff ℝ ∞ L) {r : ℝ} (hr : 0<r) :
    longitudeMinimum (angularRotation L P b t) r =ᶠ[𝓝 0] fun _=>0 := by
  let C : Submodule ℝ E₄ := LinearMap.range (LinearMap.inr ℝ E₂ E₂)
  have hfix : fixed reflectCoords=LinearMap.range (LinearMap.inl ℝ E₂ E₂) := by
    ext x
    rw [fixed_iff]; constructor
    · intro h; exact ⟨x.1,Prod.ext rfl h.symm⟩
    · rintro ⟨u,rfl⟩; rfl
  have hC : IsCompl C (fixed reflectCoords) := by rw [hfix]; exact LinearMap.isCompl_range_inl_inr.symm
  let G := angularRotation L P b t
  let V := graphCurvature G 0 (angleInclude X) (angleInclude Y) (graphFirst C.subtypeL) (graphSecond C.subtypeL)
  let T' (n : C × C) : E₄ := (n.1.val.2,n.2.val.2)
  have htan (n : C) : n.val=(0,n.val.2) := by obtain ⟨x,hx⟩ := n.property; have he : n.val.1=0 := congrArg Prod.fst hx.symm; exact Prod.ext he rfl
  have he (s : ℝ) (n : C × C) : V (s,n)=longitudeGraph G (s,T' n) := by
    change coordinateCurvature _ _ (angleInclude X+n.1.val) (angleInclude Y+n.2.val)=
      coordinateCurvature _ _ (angleInclude X+(0,n.1.val.2)) (angleInclude Y+(0,n.2.val.2))
    rw [htan n.1,htan n.2]
  have hsur : Function.Surjective T' := by
    intro v; exact ⟨(⟨(0,v.1),⟨v.1,rfl⟩⟩,⟨(0,v.2),⟨v.2,rfl⟩⟩),rfl⟩
  obtain ⟨ψ,h₀,hs,hm⟩ := angularRotation_stationary ht L hL hp _ _ (angleInclude_mem X) (angleInclude_mem Y) C hC
  have hc : Continuous T' := (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hball : ∀ᶠ s in 𝓝 0,T' (ψ s) ∈ closedBall 0 r := by
    have hzero : T' (ψ 0)=0 := by rw [h₀]; rfl
    apply ((hc.continuousAt.comp hs.continuousAt).tendsto).eventually
    simp only [Function.comp_apply,hzero]
    exact closedBall_mem_nhds _ hr
  filter_upwards [hm,hball] with s h hb
  apply IsLeast.csInf_eq
  refine ⟨⟨T' (ψ s),hb,(he s _).symm.trans h.2.1⟩,?_⟩
  rintro _ ⟨v,_,rfl⟩
  obtain ⟨n,rfl⟩ := hsur v
  exact (h.2.2 n).trans_eq (he s n)

/-- Applying the two-axis rotation lemma to an actual longitude minimum eliminates
the plane Hessian and the stationary-branch hypotheses from its statement. -/
theorem twoAxis_longitude {P : T} {b w z : Vec} (hp : Equatorial P b) (hw : w ⬝ᵥ b=0) (hz : z ⬝ᵥ b=0)
    {t : ℝ} (ht : 0<t) (hgen : (P.1 ⬝ᵥ P.2)^2<1) {G : Family} (hg : ContDiff ℝ ∞ G)
    (hbg : slice G 0=tensor (metricField P b t))
    (a c : Angle →L[ℝ] ℝ) (η ξ : LocalComparison.Form)
    (hη : ∀ U,Differentiable ℝ (fun x=>η x U)) (hξ : ∀ U,Differentiable ℝ (fun x=>ξ x U))
    (ha : ∀ x∈fixed reflectCoords,∀ U,η x U=a (readAngle U)) (hc : ∀ x∈fixed reflectCoords,∀ U,ξ x U=c (readAngle U))
    (h₁ : slice (timeD G) 0=product (killingForm P b w ht) η+product (killingForm P b z ht) ξ) {r : ℝ} (hr : 0<r) :
    let D := a.smulRight w+c.smulRight z
    let Δ := fun U W=>angularCoefficient G 0 angleInclude U W-gramEntry (torusPoint P b) D ht U W
    iteratedDeriv 2 (longitudeMinimum G r) 0/2=operator (Δ X X) (Δ Y Y) (Δ X Y) 0 := by
  obtain ⟨L,hL,hf,Ω,hΩ,hx,hj⟩ := twoAxis_reference hp hw hz ht a c η ξ hη hξ ha hc G h₁
  let H := angularRotation L P b t
  have hh := angularRotation_smooth hL P b ht
  have hH₀ := angularRotation_base hL P b ht
  obtain ⟨hinj,φ,hφ,hφ₀,hs,hm⟩ := longitude_stationary hp ht hgen hg hbg hr
  obtain ⟨_,ψ,hψ,hψ₀,hs',hm'⟩ := longitude_stationary hp ht hgen hh hH₀ hr
  have hn := (angular_regular hp ht).ne_zero
  have hzero : (fun s=>longitudeGraph H (s,ψ s)) =ᶠ[𝓝 0] fun _=>0 := hm'.symm.trans (longitude_rotation_zero hp ht hL hr)
  have h := (reduced_quadratic hg hh hΩ hj (hbg.trans hH₀.symm) hx (fixed reflectCoords).zero_mem
    (angleInclude_mem X) (angleInclude_mem Y) (hbg ▸ hn) (fun U hU W hW Z=>by rw [hbg]; exact parallel_frame hp ht (fixed reflectCoords).zero_mem hU hW Z)
    longitudeLift₁ longitudeLift₂ (hφ.of_le (by simp)) (hψ.of_le (by simp)) hφ₀ hψ₀ hinj hs hs').2
  change (iteratedDeriv 2 (fun s=>longitudeGraph G (s,φ s)) 0-iteratedDeriv 2 (fun s=>longitudeGraph H (s,ψ s)) 0)/2=_ at h
  rw [hzero.iteratedDeriv_eq 2] at h
  rw [show iteratedDeriv 2 (fun _ : ℝ=>(0:ℝ)) 0=0 by simp,sub_zero] at h
  rw [hm.iteratedDeriv_eq 2,h]
  have hz₀ : (0:E₄)+angleInclude (0:Angle)=0 := by simp
  have hrot := rotation_operator hg hh 0 angleInclude ht (torusPoint P b) b 0 (a.smulRight w+c.smulRight z)
    (fun q=>equatorial_param hp (angleVector q)) 0 (by
      filter_upwards [hf] with q hq U W
      apply pullback_angular_coefficient hh 0 angleInclude ht (torusPoint P b) b 0 _ L q U W
        (hL.differentiable (by simp) _) hq.1 hq.2
      apply Filter.Eventually.of_forall; intro s
      simp only [zero_add]
      rw [angularRotation_apply hL _ _ ht]
      change pullback _ _ _ (fderiv ℝ (param P b) (angleVector q,0) (angleVector U,0))
        (fderiv ℝ (param P b) (angleVector q,0) (angleVector W,0)) _ = _
      rw [angular_differential hp,angular_differential hp]; rfl)
  simpa only [hz₀] using hrot

end Petersen.GaugeComparison
