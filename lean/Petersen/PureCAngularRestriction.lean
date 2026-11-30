import Petersen.PureCAngularPair
import Petersen.SmoothDeformation

/-! # Constant angular restriction of the actual pure c Schur metric -/

noncomputable section
open Manifold Matrix Filter Topology
open scoped Matrix ContDiff
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background FlatCoordinates Perturbation MetricFamily
local notation "T" => Background.Total

def cBase (t c s : ℝ) := 1/(2*(1+t))+(s*c+s^2*c^2/(2*(1+t)))*(1/(2*(1+t)))^2

def cAngular (t c s : ℝ) (U W : Angle) :=
  let m := cMixed t c s
  let n := cVertical t c s
  U.1*W.1*cBase t c s + (U.2+(m/n)*U.1)*(W.2+(m/n)*W.1)*n

/-- The metric on a pair of longitude vectors has an explicit constant
two-by-two Gram matrix. The vertical orthogonality equation also tests the
latitude directions of the full sphere bundle. -/
theorem pureC_angular {t : ℝ} (ht : 0<t) (c : ℝ) (f : Petersen.Total → CorrectionValues) (s : ℝ)
    (hf : SmoothCorrections f) (hz : ∀ p, (f p).chi = 0) (hpos : FamilyPositive ht (pureC c) f s)
    {P : T} (hb : Equatorial P ez) (q U W : Angle) :
    paramTensor (smoothTotal ht (pureC c) f s hf hpos) (sphereParam hb) (angleInclude q) (angleInclude U) (angleInclude W) =
      cAngular t c s U W := by
  let p := sphereParam hb (angleInclude q)
  let A : Angle →L[ℝ] E₄ := (mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hb) (angleInclude q) : E₄ →L[ℝ] E₄).comp angleInclude
  let g := smoothTotal ht (pureC c) f s hf hpos
  let F : E₄ →L[ℝ] E₄ →L[ℝ] ℝ := g.inner p
  let m := cMixed t c s
  let n := cVertical t c s
  let B := ez ⨯₃ Cheeger.point p.1
  let V := ez ⨯₃ Cheeger.point p.2
  have hp : Equatorial (Cheeger.ambientPoint p) ez := by
    change Equatorial (Cheeger.ambientPoint (sphereParam hb _)) ez; rw [sphereParam_ambient]
    exact equatorial_param hb (angleVector q)
  have hA (v : Angle) : Cheeger.ambientD p (A v) = angular (Cheeger.ambientPoint p) ez v.1 v.2 := by
    rw [show Cheeger.ambientPoint p = torusPoint P ez q from sphereParam_ambient hb _]
    exact (sphereParam_differential hb _ (angleInclude v)).trans (angular_differential hb (angleVector q) (angleVector v))
  let Z := A (0,1)
  have hZv : Cheeger.sphereDifferential p.2 Z.2 = V := by
    have h := congrArg Prod.snd (hA (0,1))
    change Cheeger.sphereDifferential p.2 Z.2 = (1:ℝ) • V at h
    simpa using h
  have hZ₀ : Z.1 = 0 := by
    apply Cheeger.sphereDifferential_injective p.1
    have h := congrArg Prod.fst (hA (0,1))
    change Cheeger.sphereDifferential p.1 Z.1 = (0:ℝ) • B at h
    exact (h.trans (zero_smul ℝ B)).trans (Cheeger.sphereDifferential p.1).map_zero.symm
  have hZ : Z = (0,Z.2) := Prod.ext hZ₀ rfl
  have hunit : V ⬝ᵥ V = 1 := by
    change (ez ⨯₃ (Cheeger.ambientPoint p).2) ⬝ᵥ (ez ⨯₃ (Cheeger.ambientPoint p).2) = 1
    rw [cross_dot_cross,hp.axis_unit,hp.second_unit,hp.second_perp,dotProduct_comm ez,hp.second_perp]; norm_num
  have hvertical (v : Angle) (z : E₂) : F (A v) (0,z) = (m*v.1+n*v.2)*(V ⬝ᵥ Cheeger.sphereDifferential p.2 z) :=
    pureC_mixed_vertical ht c f s hf hz hpos p hp _ _ _ (hA v) z
  have hZZ : F Z Z = n := by
    calc F Z Z = F (A (0,1)) (0,Z.2) := congrArg (F Z) hZ
         _ = _ := by rw [hvertical,hZv,hunit]; simp
  have hn : n ≠ 0 := by
    have hne : Z ≠ 0 := by
      intro h
      have h0 : V = 0 := hZv.symm.trans (by rw [h]; exact (Cheeger.sphereDifferential p.2).map_zero)
      simp [h0] at hunit
    exact ((g.pos p Z hne).trans_eq hZZ).ne'
  let H := A (1,-(m/n))
  have hH : Horizontal g p H := by
    intro v hv
    have h : v = (0,v.2) := Prod.ext ((projDifferential_apply p v).symm.trans hv) (rfl : v.2 = v.2)
    change F H v = 0
    rw [show v = (0,v.2) from h]
    change F (A (1,-(m/n))) (0,v.2) = 0
    rw [hvertical]
    change (m*1+n*(-(m/n)))*_ = 0; field_simp [hn]; ring
  have hHZ : F H Z = 0 := hH Z ((projDifferential_apply p Z).trans hZ₀)
  have hHH : F H H = cBase t c s := by
    have h := (smooth_projection ht (pureC c) f s hf hpos p).2 H H hH hH
    rw [smoothBase_inner,projDifferential_apply] at h
    have hB : Cheeger.sphereDifferential p.1 H.1 = B := by
      have h' := congrArg Prod.fst (hA (1,-(m/n)))
      change Cheeger.sphereDifferential p.1 H.1 = (1:ℝ) • B at h'
      simpa using h'
    rw [hB] at h
    exact h.trans (angular_base_value rfl hp.first_unit hp.first_perp t c s)
  have he (v : Angle) : A v = v.1 • H + (v.2+(m/n)*v.1) • Z := by
    rw [←A.map_smul,←A.map_smul,←A.map_add]
    congr 1; apply Prod.ext <;> dsimp <;> ring
  change F (A U) (A W) = _
  rw [he U,he W]
  have hZH : F Z H = 0 := (g.symm p Z H).trans hHZ
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hHH,hHZ,hZH,hZZ]
  unfold cAngular; dsimp only; dsimp only [m,n]; ring

theorem pureC_parallel {t : ℝ} (ht : 0<t) (c : ℝ) (f : Petersen.Total → CorrectionValues) (s : ℝ)
    (hf : SmoothCorrections f) (hz : ∀ p, (f p).chi = 0) (hpos : FamilyPositive ht (pureC c) f s)
    {P : T} (hb : Equatorial P ez) :
    ParallelRestriction (fixed reflectCoords) (paramTensor (smoothTotal ht (pureC c) f s hf hpos) (sphereParam hb)) := by
  intro U hU W hW x hx
  rw [←angle_reconstruct_tangent hx,←angle_reconstruct_tangent hU,←angle_reconstruct_tangent hW,
    pureC_angular ht c f s hf hz hpos hb,←angleInclude.map_zero,pureC_angular ht c f s hf hz hpos hb]

end Petersen.GaugeComparison
