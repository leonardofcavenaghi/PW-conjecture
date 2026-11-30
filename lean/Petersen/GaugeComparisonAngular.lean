import Petersen.GaugeComparison
import Petersen.RotationGauge

/-! # The angular Gram operator in the reduced quadratic comparison -/

noncomputable section
open Filter Topology
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularVariation Background Perturbation RotationExpansion

/-- Normalized second coefficient evaluated on the two angular coordinate
vectors in an affine parameterization of the torus. -/
def angularCoefficient (G : Family) (a : E₄) (j : Angle →L[ℝ] E₄) (U V : Angle) (q : Angle) :=
  (timeD (timeD G) (0,a+j q) (j U) (j V))/2

def gramEntry (P : Angle → Background.Total) (D : Angle →L[ℝ] Background.Vec)
    {t : ℝ} (ht : 0<t) (U V q : Angle) :=
  metric (P q) ht (rotation (P q) (D U)) (rotation (P q) (D V))/4

private theorem affine_hessian {f : E₄ → ℝ} (hf : ContDiff ℝ ∞ f) (a : E₄)
    (j : Angle →L[ℝ] E₄) (q U V : Angle) :
    iteratedFDeriv ℝ 2 (fun q => f (a+j q)) q ![U,V] =
      direction (j U) (direction (j V) f) (a+j q) := by
  have h (r : Angle) : HasFDerivAt (fun p => a+j p) j r := affine_hasFDerivAt a j r
  have he : fderiv ℝ (fun q => f (a+j q)) = fun r => (fderiv ℝ f (a+j r)).comp j :=
    funext fun r => ((hf.differentiable (by simp) _).hasFDerivAt.comp r (h r)).fderiv
  rw [iteratedFDeriv_two_apply,he]
  have h₂ := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (a+j q)
  have lhs := ((h₂.hasFDerivAt.comp q (h q)).clm_comp (hasFDerivAt_const j q)).fderiv
  have rhs := ((ContinuousLinearMap.apply ℝ ℝ (j V)).hasFDerivAt.comp _ h₂.hasFDerivAt).fderiv
  change fderiv ℝ (fun r => (fderiv ℝ f (a+j r)).comp j) q U V =
    fderiv ℝ (fun y => fderiv ℝ f y (j V)) (a+j q) (j U)
  simp only [Function.comp_apply] at lhs
  rw [lhs]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,
    map_zero,ContinuousLinearMap.flip_apply,ContinuousLinearMap.compL_apply,zero_add]
  exact (congrArg (fun L : E₄ →L[ℝ] ℝ => L (j U)) rhs).symm

/-- Restricting the principal curvature operator to the angular plane
expresses it in the two longitude coordinates of the torus. -/
theorem principal_on_angles {H : ChartTensor} (hH : SmoothComponents H) (a : E₄)
    (j : Angle →L[ℝ] E₄) (q : Angle) :
    let e := fun U V r => H (a+j r) (j U) (j V)
    principalCurvature H (a+j q) (j X) (j Y) = operator (e X X) (e Y Y) (e X Y) q := by
  simp only [operator,affine_hessian (hH _ _),principalCurvature]

private theorem entry_smooth {G : Family} (hg : ContDiff ℝ ∞ G) (a : E₄)
    (j : Angle →L[ℝ] E₄) (U V : Angle) : ContDiff ℝ ∞ (angularCoefficient G a j U V) :=
  (((slice_smooth (timeD_smooth (timeD_smooth hg)) 0 (j U) (j V)).comp
    (affine_smooth a j)).div_const 2)

/-- Restriction of the coordinate principal curvature operator to the angular
torus coordinates, including the factorial in each metric coefficient. -/
theorem angular_principal {G H : Family} (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H)
    (a : E₄) (j : Angle →L[ℝ] E₄) (q : Angle) :
    let Δ := fun U V => angularCoefficient G a j U V - angularCoefficient H a j U V
    principalCurvature (slice (secondDifference G H) 0) (a+j q) (j X) (j Y) / 2 =
      operator (Δ X X) (Δ Y Y) (Δ X Y) q := by
  let F := slice (secondDifference G H) 0
  have hF : SmoothComponents F := slice_smooth
    ((timeD_smooth (timeD_smooth hg)).sub (timeD_smooth (timeD_smooth hh))) 0
  have he (U V : Angle) : angularCoefficient G a j U V - angularCoefficient H a j U V =
      (1/2 : ℝ) • (fun r => F (a+j r) (j U) (j V)) := by
    funext r; simp [angularCoefficient,F,secondDifference,slice,smul_eq_mul]; ring
  have hd (U V Z W : Angle) : iteratedFDeriv ℝ 2
      (angularCoefficient G a j Z W - angularCoefficient H a j Z W) q ![U,V] =
      (direction (j U) (direction (j V) fun y => F y (j Z) (j W)) (a+j q))/2 := by
    rw [he]
    have hs : ContDiff ℝ ∞ (fun r => F (a+j r) (j Z) (j W)) :=
      (hF (j Z) (j W)).comp (affine_smooth a j)
    rw [iteratedFDeriv_const_smul_apply (hs.of_le (by exact WithTop.coe_le_coe.mpr (le_top (a := (2:ℕ∞)))) : ContDiff ℝ 2 _).contDiffAt]
    simp only [ContinuousMultilinearMap.smul_apply,smul_eq_mul,affine_hessian (hF _ _)]
    ring
  change _ = _ - (_+_)/2
  rw [hd,hd,hd]
  dsimp [principalCurvature,F]
  ring

theorem pullback_angular_coefficient {H : Family} (hh : ContDiff ℝ ∞ H) (a : E₄)
    (j : Angle →L[ℝ] E₄) {t : ℝ} (ht : 0<t) (P : Angle → Background.Total) (b u : Background.Vec)
    (D : Angle →L[ℝ] Background.Vec) (L : Background.Total → Background.Vec)
    (q U V : Angle) (hL : DifferentiableAt ℝ L (P q)) (haxis : L (P q) = u + D q)
    (hd : ∀ W : Angle, fderiv ℝ L (P q) (angular (P q) b W.1 W.2) = D W)
    (hH : (fun s => H (s,a+j q) (j U) (j V)) =ᶠ[𝓝 0]
      pullback L ht (P q) (angular (P q) b U.1 U.2) (angular (P q) b V.1 V.2)) :
    angularCoefficient H a j U V q = gramEntry P D ht U V q + bracketEntry P b u D ht U V q := by
  have h := (Expression.entry (j U) (j V)).parameter_second hh 0 (a+j q)
  change iteratedDeriv 2 (fun s => H (s,a+j q) (j U) (j V)) 0 = _ at h
  simp only [Expression.spatial,slice] at h
  rw [hH.iteratedDeriv_eq 2] at h
  unfold angularCoefficient
  rw [←h]
  rw [(pullback_coefficients hL _ _ ht).2]
  simp only [hd,haxis,gramEntry,bracketEntry]

private theorem bracket_smooth (P : Angle → Background.Total) (b u : Background.Vec)
    (D : Angle →L[ℝ] Background.Vec) (hP : ∀ q, Equatorial (P q) b) {t : ℝ} (ht : 0<t) (U V : Angle) :
    ContDiff ℝ ∞ (bracketEntry P b u D ht U V) := by
  have hc (r Z W : Angle) :
      metric (P r) ht (rotation (P r) (D Z ⨯₃ (u+D r))) (angular (P r) b W.1 W.2) =
      (W.1+W.2)/(2*(1+2*t)) * ((Cheeger.dotB b).comp (hat (D Z))) (u+D r) := by
    change Perturbation.flat (P r) ht (rotation (P r) (D Z ⨯₃ (u+D r))) (angular (P r) b W.1 W.2) =
      _ * (b ⬝ᵥ (D Z ⨯₃ (u+D r)))
    rw [rotation_flat_angular (hP r) ht,dotProduct_comm]
  have he (r : Angle) := metric_symmetric (P r) ht (angular (P r) b U.1 U.2)
    (rotation (P r) (D V ⨯₃ (u + D r)))
  change ContDiff ℝ ∞ (fun q => bracketEntry P b u D ht U V q)
  simp only [bracketEntry,he,hc]
  apply ContDiff.div_const
  apply ContDiff.add <;> exact contDiff_const.mul ((ContinuousLinearMap.contDiff _).comp (contDiff_const.add D.contDiff))

/-- For a chart family representing the rotating pullback, its second
coefficient contributes exactly the Gram term to the angular operator. -/
theorem rotation_operator {G H : Family} (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H)
    (a : E₄) (j : Angle →L[ℝ] E₄) {t : ℝ} (ht : 0<t)
    (P : Angle → Background.Total) (b u : Background.Vec) (D : Angle →L[ℝ] Background.Vec)
    (hP : ∀ q, Equatorial (P q) b)
    (q : Angle) (hH : ∀ᶠ r in 𝓝 q, ∀ U V, angularCoefficient H a j U V r =
      gramEntry P D ht U V r + bracketEntry P b u D ht U V r) :
    let Δ := fun U V => angularCoefficient G a j U V - gramEntry P D ht U V
    principalCurvature (slice (secondDifference G H) 0) (a+j q) (j X) (j Y) / 2 =
      operator (Δ X X) (Δ Y Y) (Δ X Y) q := by
  rw [angular_principal hg hh]
  let C := fun U V => angularCoefficient G a j U V - angularCoefficient H a j U V
  let B := bracketEntry P b u D ht
  have he (U V : Angle) : angularCoefficient G a j U V - gramEntry P D ht U V =ᶠ[𝓝 q] C U V + B U V := by
    filter_upwards [hH] with r hr
    simp only [C,B,Pi.add_apply,Pi.sub_apply,hr]; ring
  have hd (U V : Angle) : iteratedFDeriv ℝ 2 (C U V + B U V) q =
      iteratedFDeriv ℝ 2 (C U V) q + iteratedFDeriv ℝ 2 (B U V) q :=
    iteratedFDeriv_add_apply (((entry_smooth hg _ _ _ _).sub (entry_smooth hh _ _ _ _)).of_le (by exact WithTop.coe_le_coe.mpr (le_top (a := (2:ℕ∞))))).contDiffAt
      (((bracket_smooth P b u D hP ht _ _).of_le (by exact WithTop.coe_le_coe.mpr (le_top (a := (2:ℕ∞))))).contDiffAt)
  change operator (C X X) (C Y Y) (C X Y) q = _
  have he₂ (U V : Angle) := ((he U V).iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds
  dsimp only
  simp only [operator,he₂,hd,ContinuousMultilinearMap.add_apply,B,bracket_hessian_zero P b u D hP ht,add_zero]

/-- Equation (24) in an affine torus chart. The second family represents
the rotating pullback on angular vectors. Nonnegativity and a zero competitor
in the stationary graph's minimizing neighborhood force its reduced
curvature to vanish. -/
theorem reduced_rotation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G H : Family} (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H) (a : E₄) (j : Angle →L[ℝ] E₄)
    (q : Angle) {T : Submodule ℝ E₄} {Ω : Set E₄} (hΩ : IsOpen Ω)
    (hj : LocalComparison.VanishingJets T Ω (slice (firstDifference G H) 0))
    (hbg : slice G 0 = slice H 0) (hx : a+j q ∈ Ω) (htan : a+j q ∈ T) (hX : j X ∈ T) (hY : j Y ∈ T)
    (hn : (metricMatrix (slice G 0) (a+j q)).det ≠ 0)
    (hpar : ∀ u ∈ T, ∀ v ∈ T, ∀ w, christoffel (slice G 0) (a+j q) u v w = 0)
    (A B : V →L[ℝ] E₄) {φ ψ : ℝ → V} (hφ : ContDiffAt ℝ 1 φ 0) (hψ : ContDiffAt ℝ 1 ψ 0)
    (hφ₀ : φ 0 = 0) (hψ₀ : ψ 0 = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ (fun z => graphCurvature G (a+j q) (j X) (j Y) A B (0,z))) 0))
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential (graphCurvature G (a+j q) (j X) (j Y) A B) (s,φ s) = 0)
    (hs' : ∀ᶠ s in 𝓝 0, normalDifferential (graphCurvature H (a+j q) (j X) (j Y) A B) (s,ψ s) = 0)
    (hmin : ∀ᶠ s in 𝓝 0, let v := graphCurvature H (a+j q) (j X) (j Y) A B
      0 ≤ v (s,ψ s) ∧ ∃ z, v (s,ψ s) ≤ v (s,z) ∧ v (s,z) = 0)
    {t : ℝ} (ht : 0<t) (P : Angle → Background.Total) (b u : Background.Vec) (D : Angle →L[ℝ] Background.Vec)
    (hP : ∀ r, Equatorial (P r) b)
    (L : Background.Total → Background.Vec)
    (hrep : ∀ᶠ r in 𝓝 q, DifferentiableAt ℝ L (P r) ∧ L (P r) = u+D r ∧
      (∀ W : Angle, fderiv ℝ L (P r) (angular (P r) b W.1 W.2) = D W) ∧
      ∀ U V : Angle, (fun s => H (s,a+j r) (j U) (j V)) =ᶠ[𝓝 0]
        pullback L ht (P r) (angular (P r) b U.1 U.2) (angular (P r) b V.1 V.2)) :
    let Δ := fun U V => angularCoefficient G a j U V - gramEntry P D ht U V
    iteratedDeriv 2 (fun s => graphCurvature G (a+j q) (j X) (j Y) A B (s,φ s)) 0 / 2 =
      operator (Δ X X) (Δ Y Y) (Δ X Y) q := by
  have hz : (fun s => graphCurvature H (a+j q) (j X) (j Y) A B (s,ψ s)) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [hmin] with s h
    obtain ⟨hp,z,hle,hzero⟩ := h
    exact le_antisymm (hzero ▸ hle) hp
  have hcomp := (reduced_quadratic hg hh hΩ hj hbg hx htan hX hY hn hpar A B hφ hψ hφ₀ hψ₀ hinj hs hs').2
  rw [hz.iteratedDeriv_eq 2] at hcomp
  rw [show iteratedDeriv 2 (fun _ : ℝ => (0:ℝ)) 0 = 0 by simp,sub_zero] at hcomp
  apply hcomp.trans (rotation_operator hg hh a j ht P b u D hP q ?_)
  filter_upwards [hrep] with r h
  intro U V
  exact pullback_angular_coefficient hh a j ht P b u D L r U V h.1 h.2.1 h.2.2.1 (h.2.2.2 U V)

end Petersen.GaugeComparison
