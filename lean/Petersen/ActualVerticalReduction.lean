import Petersen.VerticalGaugeReduction
import Petersen.AssembledFirstVariation

/-! # The d² cancellation for the actual smooth assembled metric family -/

noncomputable section
open Manifold Filter Topology
open scoped ContDiff
namespace Petersen.GaugeComparison
open AngularVariation AngularChart FlatCoordinates Background Perturbation MetricFamily
local notation "T" => Background.Total

/-- Any smooth angular coordinate representative of the realized pure-d
family satisfies the actual d² cancellation at a nondegenerate stationary
fixed-base plane. -/
theorem actual_vertical_reduced_zero {P : T} (hb : Equatorial P ez) {t : ℝ} (ht : 0<t)
    (f : Petersen.Total → CorrectionValues) (hf : SmoothCorrections f) {G : Family} (hg : ContDiff ℝ ∞ G)
    (hG : ∀ᶠ s in 𝓝 0, ∀ x U W,
      let p := sphereParam hb x
      let A := mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hb) x
      G (s,x) U W = assembled ht (pureD 1) f s p (A U) (A W))
    (C : Submodule ℝ E₄) (hC : IsCompl C (fixed reflectCoords)) {φ : ℝ → C × C}
    (hφ : ContDiffAt ℝ 1 φ 0) (hφ₀ : φ 0 = 0)
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ (fun z => graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL) (0,z))) 0))
    (hs : ∀ᶠ s in 𝓝 0, normalDifferential (graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL)) (s,φ s) = 0) :
    iteratedDeriv 2 (fun s => graphCurvature G 0 (angleInclude X) (angleInclude Y)
      (graphFirst C.subtypeL) (graphSecond C.subtypeL) (s,φ s)) 0 / 2 = 0 := by
  have hw : ex ⬝ᵥ ez = 0 := by norm_num [ex,ez,dotProduct,Fin.sum_univ_three]; exact Or.inl rfl
  apply vertical_channel_reduced_zero hb hw ht hg _ _ _ C hC hφ hφ₀ hinj hs
  · funext x u w
    rw [slice,hG.self_of_nhds x u w,assembled_zero]
    exact (actual_metric hb ht x u w).symm
  · funext x u w
    have hd := (Expression.entry u w).parameter_deriv hg 0 x
    simp only [Expression.spatial,slice] at hd
    let r := sphereParam hb
    let A : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel r x
    have hE : (fun s => G (s,x) u w) =ᶠ[𝓝 0] fun s => assembled ht (pureD 1) f s (r x) (A u) (A w) :=
      hG.mono fun s hs => hs x u w
    have he := hE.deriv_eq (𝕜:=ℝ)
    dsimp only [A,r] at he
    rw [hd.deriv,assembled_first ht _ _ hf] at he
    have he' := he.trans (congrArg₂ (fun a b : T => first (Cheeger.ambientPoint (sphereParam hb x)) ht (pureD 1) a b)
      (sphereParam_differential hb x u) (sphereParam_differential hb x w))
    rw [sphereParam_ambient] at he' 
    change timeD G (0,x) u w = _
    rw [he']; simp [pureD,first,LocalComparison.product,killingForm,verticalForm,sym_apply]; ring
  · intro u w q
    let x := angleInclude q
    let p := sphereParam hb x
    let A : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hb) x
    let p' := torusPoint P ez q
    have hp : Cheeger.ambientPoint p = p' := sphereParam_ambient hb x
    have hD (v : Angle) : Cheeger.ambientD p (A (angleInclude v)) = angular p' ez v.1 v.2 :=
      (sphereParam_differential hb x (angleInclude v)).trans (angular_differential hb (angleVector q) (angleVector v))
    have hQ : Equatorial (Cheeger.ambientPoint p) ez := hp ▸ equatorial_param hb (angleVector q)
    have htan (v : Angle) : Cheeger.ambientD p (A (angleInclude v)) ∈ angularPlane (Cheeger.ambientPoint p) ez :=
      mem_angularPlane.mpr ⟨_,_,by rw [hp,hD]⟩
    let U := A (angleInclude u)
    let W := A (angleInclude w)
    have he : (fun s => G (s,x) (angleInclude u) (angleInclude w)) =ᶠ[𝓝 0]
        fun s => prescribed ht (pureD 1) f s p U W := by
      filter_upwards [hG,eventually_vert_positive ht (pureD 1) hf] with s hs hpos
      exact (hs _ _ _).trans (pureD_assembled_angular ht _ f s hf hpos p hQ _ _ (htan u) (htan w))
    have hd := (Expression.entry (angleInclude u) (angleInclude w)).parameter_second hg 0 x
    simp only [Expression.spatial,slice] at hd
    rw [he.iteratedDeriv_eq 2] at hd
    have h₂ := polynomial_coeff (Cheeger.totalPair ht p U W) (first (Cheeger.ambientPoint p) ht (pureD 1) (Cheeger.ambientD p U) (Cheeger.ambientD p W))
      (second (Cheeger.ambientPoint p) ht (pureD 1) (f p) (Cheeger.ambientD p U) (Cheeger.ambientD p W)) (third (Cheeger.ambientPoint p) ht (f p) (Cheeger.ambientD p U) (Cheeger.ambientD p W)) (2:Fin 4)
    change iteratedDeriv 2 (fun s => prescribed ht (pureD 1) f s p U W) 0 / ↑(2:ℕ).factorial =
      second (Cheeger.ambientPoint p) ht (pureD 1) (f p) (Cheeger.ambientD p U) (Cheeger.ambientD p W) at h₂
    rw [hd] at h₂
    norm_num [Nat.factorial] at h₂
    rw [angularCoefficient,zero_add]
    change timeD (timeD G) (0,x) _ _ / 2 = _
    rw [h₂,hp,show Cheeger.ambientD p U = _ from hD u,show Cheeger.ambientD p W = _ from hD w]
    simp [second,pureD,p',div_eq_mul_inv,mul_comm]

end Petersen.GaugeComparison
