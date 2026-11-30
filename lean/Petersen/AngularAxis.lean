import Petersen.AngularRotationMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Smooth local affine rotation axes on the equatorial tori -/

noncomputable section
open Manifold Filter Topology Matrix
open scoped ContDiff Matrix
open Real (sin cos sin_zero arcsin arcsin_sin contDiffAt_arcsin continuous_sin pi_pos)
namespace Petersen.AngularChart
open Background RotationExpansion AngularVariation
local notation "T" => Background.Total
local notation "V" => Background.Vec

/-- Longitude coordinates in the two Euclidean model factors. -/
def angleVector : Angle →L[ℝ] E₂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q : Angle => WithLp.toLp 2 ![q.1,q.2]
    map_add' := by intro a b; ext i; fin_cases i <;> rfl
    map_smul' := by intro a b; ext i; fin_cases i <;> rfl }

def angleInclude : Angle →L[ℝ] E₄ := (ContinuousLinearMap.inl ℝ E₂ E₂).comp angleVector
def torusPoint (P : T) (b : V) (q : Angle) := param P b (angleInclude q)

@[simp] theorem angle_zero (q : Angle) : angleVector q 0 = q.1 := rfl
@[simp] theorem angle_one (q : Angle) : angleVector q 1 = q.2 := rfl
@[simp] theorem angleInclude_mem (q : Angle) : angleInclude q ∈ FlatCoordinates.fixed reflectCoords := (fixed_iff _).2 rfl

theorem torusPoint_zero (P : T) (b : V) : torusPoint P b 0 = P := by
  simp [torusPoint,param,circle]

theorem torusPoint_deriv {P : T} {b : V} (hb : Equatorial P b) (q W : Angle) :
    fderiv ℝ (torusPoint P b) q W = angular (torusPoint P b q) b W.1 W.2 := by
  have hd := ((param_smooth P b).differentiable (by simp) _).hasFDerivAt.comp q angleInclude.hasFDerivAt
  exact (congrArg (fun M : Angle →L[ℝ] T => M W) hd.fderiv).trans (angular_differential hb (angleVector q) (angleVector W))

/-- A smooth scalar coordinate which agrees with arcsine near zero. Its
definition outside the equatorial patch has no geometric effect. -/
private theorem smooth_asin : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (fun θ => f (sin θ)) =ᶠ[𝓝 0] id := by
  have n₁ : ∀ᶠ y : ℝ in 𝓝 0, y ≠ -1 := isOpen_ne.mem_nhds (by norm_num)
  have n₂ : ∀ᶠ y : ℝ in 𝓝 0, y ≠ 1 := isOpen_ne.mem_nhds (by norm_num)
  obtain ⟨f,hf,he⟩ := smooth_extension arcsin 0 ((n₁.and n₂).mono fun y hy => contDiffAt_arcsin hy.1 hy.2)
  refine ⟨f,hf,?_⟩
  have hsin : Tendsto sin (𝓝 0) (𝓝 0) := by simpa using (continuous_sin.continuousAt (x := (0:ℝ))).tendsto
  filter_upwards [hsin.eventually he,Ioo_mem_nhds (show -(Real.pi/2)<0 by linarith [pi_pos])
    (show (0:ℝ)<Real.pi/2 by linarith [pi_pos])] with θ h hθ
  exact h.trans (arcsin_sin hθ.1.le hθ.2.le)

private def readout (P : T) (b : V) : T →L[ℝ] Angle :=
  ((Cheeger.dotB (b ⨯₃ P.1)).comp (ContinuousLinearMap.fst ℝ V V)).prod
    ((Cheeger.dotB (b ⨯₃ P.2)).comp (ContinuousLinearMap.snd ℝ V V))

private theorem circle_readout {p b : V} (hp : p ⬝ᵥ p = 1) (hb : b ⬝ᵥ b = 1) (ho : p ⬝ᵥ b = 0) (θ : ℝ) :
    (b ⨯₃ p) ⬝ᵥ circle p b θ = sin θ := by
  have hh : (b ⨯₃ p) ⬝ᵥ (b ⨯₃ p) = 1 := by rw [cross_dot_cross,hp,hb,ho,dotProduct_comm b,ho]; norm_num
  simp [circle,dotProduct_add,dotProduct_smul,hh,dotProduct_comm (b ⨯₃ p) p]

private theorem readout_torus {P : T} {b : V} (hb : Equatorial P b) (q : Angle) :
    readout P b (torusPoint P b q) = (sin q.1,sin q.2) := by
  change ((b ⨯₃ P.1) ⬝ᵥ sphereVector P.1 b q.1 0,(b ⨯₃ P.2) ⬝ᵥ sphereVector P.2 b q.2 0) = _
  simp [circle_readout hb.first_unit hb.axis_unit hb.first_perp,circle_readout hb.second_unit hb.axis_unit hb.second_perp]

private theorem readout_lat (P : T) (b : V) (r s : ℝ) :
    readout P b (r • b,s • b) = 0 := by
  change ((b ⨯₃ P.1) ⬝ᵥ (r • b),(b ⨯₃ P.2) ⬝ᵥ (s • b)) = 0
  simp [dotProduct_smul,dotProduct_comm (b ⨯₃ P.1) b,dotProduct_comm (b ⨯₃ P.2) b]

/-- Every affine angular axis is realized by a globally smooth ambient axis.
Its derivative agrees with the affine slope tangentially and vanishes on
both latitude directions. -/
theorem affine_potential {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : T} {b : V} (hb : Equatorial P b) (u : W) (D : Angle →L[ℝ] W) :
    ∃ L : T → W, ContDiff ℝ ∞ L ∧
      (∀ (p : T) (r s : ℝ), fderiv ℝ L p (r • b,s • b) = 0) ∧
      ∀ᶠ q in 𝓝 (0:Angle), L (torusPoint P b q) = u+D q ∧
        ∀ z : Angle, fderiv ℝ L (torusPoint P b q) (angular (torusPoint P b q) b z.1 z.2) = D z := by
  obtain ⟨f,hf,hf₀⟩ := smooth_asin
  let k : Angle → W := fun x => u+D (f x.1,f x.2)
  let L := k ∘ readout P b
  have hk : ContDiff ℝ ∞ k := contDiff_const.add (D.contDiff.comp ((hf.comp contDiff_fst).prodMk (hf.comp contDiff_snd)))
  have hL := hk.comp (readout P b).contDiff
  refine ⟨L,hL,?_,?_⟩
  · intro p r s
    rw [show fderiv ℝ L p = _ from fderiv_comp p (hk.differentiable (by simp) _) (readout P b).differentiableAt,
      (readout P b).fderiv,ContinuousLinearMap.comp_apply,readout_lat,map_zero]
  · have ht : ContDiff ℝ ∞ (torusPoint P b) := (param_smooth P b).comp angleInclude.contDiff
    have hv : L ∘ torusPoint P b =ᶠ[𝓝 0] fun q => u+D q := by
      filter_upwards [(continuous_fst.continuousAt : ContinuousAt (Prod.fst : Angle → ℝ) 0).tendsto.eventually hf₀,
        (continuous_snd.continuousAt : ContinuousAt (Prod.snd : Angle → ℝ) 0).tendsto.eventually hf₀] with q h₁ h₂
      simp only [L,Function.comp_apply,readout_torus hb,k]
      exact congrArg (fun x : Angle => u+D x) (Prod.ext h₁ h₂)
    filter_upwards [hv.eventuallyEq_nhds] with q hq
    refine ⟨hq.eq_of_nhds,fun z => ?_⟩
    have hd := hq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp q (hL.differentiable (by simp) _) (ht.differentiable (by simp) _),
      (D.hasFDerivAt.const_add u).fderiv] at hd
    rw [←torusPoint_deriv hb]
    exact congrArg (fun M : Angle →L[ℝ] W => M z) hd

theorem affine_axis {P : T} {b : V} (hb : Equatorial P b) (u : V) (D : Angle →L[ℝ] V) :
    ∃ L : T → V, ContDiff ℝ ∞ L ∧
      (∀ (p : T) (r s : ℝ), fderiv ℝ L p (r • b,s • b) = 0) ∧
      ∀ᶠ q in 𝓝 (0:Angle), L (torusPoint P b q) = u+D q ∧
        ∀ W : Angle, fderiv ℝ L (torusPoint P b q) (angular (torusPoint P b q) b W.1 W.2) = D W := affine_potential hb u D

end Petersen.AngularChart
