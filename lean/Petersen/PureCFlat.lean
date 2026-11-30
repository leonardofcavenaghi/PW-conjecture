import Petersen.PureCAngularRestriction
import Petersen.ReflectionCDAssembly
import Petersen.EvenGraphMinimum

/-! # Persistent flatness and stationarity of the actual pure c equator -/

noncomputable section
open Manifold Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background FlatCoordinates Perturbation MetricFamily
local notation "T" => Background.Total

theorem pureC_param_reflect {t : ℝ} (ht : 0<t) (c : ℝ) (f : Petersen.Total → CorrectionValues) (s : ℝ)
    (hf : SmoothCorrections f) (hz : ∀ p, (f p).chi=0) (hpos : FamilyPositive ht (pureC c) f s)
    {P : T} (hb : Equatorial P ez) (x U W : E₄) :
    let g := smoothTotal ht (pureC c) f s hf hpos
    let r := sphereParam hb
    paramTensor g r (reflectCoords x) (reflectCoords U) (reflectCoords W) = paramTensor g r x U W := by
  let r := sphereParam hb
  let g := smoothTotal ht (pureC c) f s hf hpos
  have he (z a b : E₄) : paramTensor g r z a b =
      fullForm ht (pureC c) f s (r z) (fderiv ℝ (param P ez) z a) (fderiv ℝ (param P ez) z b) :=
    congrArg₂ (fun u v => fullForm ht (pureC c) f s (r z) u v) (sphereParam_differential hb z a) (sphereParam_differential hb z b)
  dsimp only
  change paramTensor g r _ _ _ = paramTensor g r _ _ _
  rw [he,he,reflection_deriv hb,reflection_deriv hb]
  have hp : Cheeger.ambientPoint (r (reflectCoords x)) = Reflection.both ez (Cheeger.ambientPoint (r x)) := by
    simp only [r,sphereParam_ambient,reflection_param hb]
  simpa only [neg_zero] using pureCD_fullForm_reflect ht c 0 s hp hz (fderiv ℝ (param P ez) x U) (fderiv ℝ (param P ez) x W)

/-- The torus plane stays exactly flat. All of its fixed-base plane graph
derivatives in the normal directions vanish to first order by reflection. -/
theorem pureC_flat_stationary {t : ℝ} (ht : 0<t) (c : ℝ) (f : Petersen.Total → CorrectionValues) (s : ℝ)
    (hf : SmoothCorrections f) (hz : ∀ p, (f p).chi=0) (hpos : FamilyPositive ht (pureC c) f s)
    {P : T} (hb : Equatorial P ez) (q U W : E₂) :
    let g := smoothTotal ht (pureC c) f s hf hpos
    let H := paramTensor g (sphereParam hb)
    coordinateCurvature H (q,0) (U,0) (W,0) = 0 ∧
      (∀ v : E₂×E₂, coordinateCurvature H (q,0) (U,-v.1) (W,-v.2) = coordinateCurvature H (q,0) (U,v.1) (W,v.2)) ∧
      fderiv ℝ (fun v : E₂×E₂ => coordinateCurvature H (q,0) (U,v.1) (W,v.2)) 0 = 0 := by
  let r := sphereParam hb
  let g := smoothTotal ht (pureC c) f s hf hpos
  obtain ⟨M,hM,hm⟩ := deformation_chart ht (pureC c) hf (σ := fun _ => s) contDiff_const (fun _ => hpos) r (sphereParam_smooth hb)
  let F : MetricField := fun x => M (0,x)
  have he : tensor F = paramTensor g r := hm 0
  have hs : ContDiff ℝ ∞ F := hM.comp (contDiff_const.prodMk contDiff_id)
  have hi (x u v : E₄) : F (reflectCoords x) (reflectCoords u) (reflectCoords v) = F x u v := by
    change tensor F _ _ _ = tensor F _ _ _; rw [he]
    exact pureC_param_reflect ht c f s hf hz hpos hb _ _ _
  have hp : ParallelRestriction (fixed reflectCoords) (tensor F) := he ▸ pureC_parallel ht c f s hf hz hpos hb
  dsimp only
  change coordinateCurvature (paramTensor g r) _ _ _ = 0 ∧ _
  rw [←he]
  have hq : ((q,0):E₄) ∈ fixed reflectCoords := (fixed_iff _).2 rfl
  have hev (v : E₂×E₂) := even_curvature_reflected hq (hs.differentiable (by simp) _) hi (U,v.1) (W,v.2)
  refine ⟨curvature_zero (fun _ _ => (hs.clm_apply contDiff_const).clm_apply contDiff_const)
    (fun z => by simp [reflectCoords_apply]) hi hp hq ((fixed_iff _).2 rfl) ((fixed_iff _).2 rfl),hev,?_⟩
  exact even_fderiv_zero hev

/-- In the actual sphere bundle, at any equatorial point and for any
angular tangent vectors, the pure-c curvature numerator vanishes for
every realized parameter. -/
theorem pureC_intrinsic_flat {t : ℝ} (ht : 0<t) (c : ℝ) (f : Petersen.Total → CorrectionValues) (s : ℝ)
    (hf : SmoothCorrections f) (hz : ∀ p, (f p).chi=0) (hpos : FamilyPositive ht (pureC c) f s)
    (p : Petersen.Total) (hp : Equatorial (Cheeger.ambientPoint p) ez) (X Y : E₄)
    (hX : Cheeger.ambientD p X ∈ angularPlane (Cheeger.ambientPoint p) ez)
    (hY : Cheeger.ambientD p Y ∈ angularPlane (Cheeger.ambientPoint p) ez) :
    curvatureNumerator (smoothTotal ht (pureC c) f s hf hpos) p X Y = 0 := by
  let r := sphereParam hp
  have he : Cheeger.ambientPoint (r 0) = Cheeger.ambientPoint p :=
    (sphereParam_ambient hp 0).trans (by simpa only [torusPoint,map_zero] using torusPoint_zero (Cheeger.ambientPoint p) ez)
  have hr : r 0 = p := Prod.ext (Subtype.ext (Cheeger.coords.injective (congrArg Prod.fst he)))
    (Subtype.ext (Cheeger.coords.injective (congrArg Prod.snd he)))
  let A : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel r 0
  have hA {Z : E₄} (hZ : Cheeger.ambientD p Z ∈ angularPlane (Cheeger.ambientPoint p) ez) :
      ∃ u : E₂, A (u,0) = Z := by
    obtain ⟨u,v,hu⟩ := mem_angularPlane.mp hZ
    let a := angleVector (u,v)
    refine ⟨a,Cheeger.ambientD_injective p ?_⟩
    have h := (sphereParam_differential hp 0 (a,0)).trans (angular_differential hp 0 a)
    change Cheeger.ambientD (r 0) (A (a,0)) = angular _ ez u v at h
    have hP : param (Cheeger.ambientPoint p) ez (0:E₄) = Cheeger.ambientPoint p := (sphereParam_ambient hp 0).symm.trans he
    change Cheeger.ambientD (r 0) (A (a,0)) = angular (param (Cheeger.ambientPoint p) ez (0:E₄)) ez u v at h
    rw [hP,hr] at h
    exact h.trans hu
  obtain ⟨u,hu⟩ := hA hX
  obtain ⟨v,hv⟩ := hA hY
  have h := intrinsic_in_param (smoothTotal ht (pureC c) f s hf hpos) (sphereParam_smooth hp)
    (0:E₄) (sphereParam_regular hp 0) (u,0) (v,0)
  change coordinateCurvature _ 0 (u,0) (v,0) = curvatureNumerator _ (r 0) (A (u,0)) (A (v,0)) at h
  rw [hu,hv,hr] at h
  exact h.symm.trans (pureC_flat_stationary ht c f s hf hz hpos hp 0 u v).1

end Petersen.GaugeComparison
