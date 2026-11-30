import Petersen.GaugeZeroReparam
import Petersen.AngularChartRank

/-! # The rotation-pullback germ in a smooth source parametrization -/

noncomputable section
open Manifold Filter Topology Set
open scoped ContDiff
namespace Petersen.RotationExpansion
open SphereChart FlatCoordinates GaugeComparison
local notation "T" => Background.Total
local notation "V" => Background.Vec
local instance : Fact (Module.finrank ℝ Cheeger.E₃ = 2+1) := ⟨by simp⟩

theorem centered_source_germ {L : T → V} (hL : ContDiff ℝ ∞ L) (r : E₄ → Total)
    (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r) :
    let p := r 0
    ∃ F : Space → E₄, ContDiff ℝ ∞ F ∧
      (∀ᶠ s in 𝓝 0, F (s,0) = 0 ∧
        (fun y => (extChartAt totalModel p).symm (F (s,y))) =ᶠ[𝓝 0] (fun y => centered L p s (r y))) ∧
      fderiv ℝ (fun y => F (0,y)) 0 = mfderiv 𝓘(ℝ,E₄) totalModel r 0 := by
  let p := r 0
  let K := fun w : Space => centered L p w.1 (r w.2)
  let C := extChartAt totalModel p
  have hK : ContMDiff 𝓘(ℝ,Space) totalModel ∞ K := (centered_joint hL p).comp
    (contDiff_fst.contMDiff.prodMk (hr.comp contDiff_snd.contMDiff))
  have h₀ : K 0 = p := centered_zero L p (r 0)
  have hdom : ∀ᶠ w in 𝓝 (0:Space), K w ∈ C.source :=
    hK.continuous.continuousAt.tendsto.eventually ((isOpen_extChartAt_source (I := totalModel) p).mem_nhds
      (by rw [h₀]; exact mem_extChartAt_source p))
  have hsm : ∀ᶠ w in 𝓝 (0:Space), ContDiffAt ℝ ∞ (C ∘ K) w := hdom.mono fun w hw =>
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (I := totalModel) (n := ∞) (by
      rwa [←extChartAt_source (I := totalModel) p])).comp w (hK w))
  obtain ⟨F,hF,he⟩ := smooth_extension (C ∘ K) 0 hsm
  have hc : ∀ᶠ w in 𝓝 (0:Space), F w = C (K w) ∧ C.symm (F w) = K w := by
    filter_upwards [hdom,he] with w hw h
    have h' : F w = C (K w) := h
    exact ⟨h',h' ▸ C.left_inv hw⟩
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hc
  refine ⟨F,hF,?_,?_⟩
  · filter_upwards [hU] with s hs
    constructor
    · have h := (hUW (mk_mem_prod hs (mem_of_mem_nhds hW))).1
      change F (s,0) = C (centered L p s p) at h
      simpa only [centered_fixed,C,center_eq_zero] using h
    · filter_upwards [hW] with y hy; exact (hUW (mk_mem_prod hs hy)).2
  · have he₀ : (fun y => F (0,y)) =ᶠ[𝓝 0] C ∘ r := by
      filter_upwards [hW] with y hy
      have h := (hUW (mk_mem_prod (mem_of_mem_nhds hU) hy)).1
      change F (0,y) = C (centered L p 0 (r y)) at h
      simpa only [centered_zero] using h
    rw [he₀.fderiv_eq,←mfderiv_eq_fderiv]
    have hchart : MDifferentiableAt totalModel 𝓘(ℝ,E₄) C (r 0) :=
      (contMDiffAt_extChartAt (I:=totalModel) (n:=∞) (x:=p)).mdifferentiableAt (by simp)
    rw [mfderiv_comp (0:E₄) hchart (hr.mdifferentiable (by simp) _)]
    change (mfderiv totalModel 𝓘(ℝ,E₄) (extChartAt totalModel p) p).comp _ = _
    rw [mfderiv_extChartAt_self]
    rfl

def rotatingParam (L : T → V) {t : ℝ} (ht : 0<t) (r : E₄ → Total) (s : ℝ) (x X Y : E₄) :=
  let D := mfderiv 𝓘(ℝ,E₄) totalModel r x
  (Cheeger.totalMetric ht).inner (sphereAct L s (r x))
    (mfderiv totalModel totalModel (sphereAct L s) (r x) (D X))
    (mfderiv totalModel totalModel (sphereAct L s) (r x) (D Y))

set_option maxHeartbeats 1800000 in
theorem parametrized_reference {L : T → V} (hL : ContDiff ℝ ∞ L) {t : ℝ} (ht : 0<t) (r : E₄ → Total)
    (hr : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r) :
    let p := r 0
    let G := chartField (Cheeger.totalMetric ht) p
    ∃ F : Space → E₄, ContDiff ℝ ∞ F ∧ (∀ᶠ s in 𝓝 0, F (s,0) = 0) ∧
      fderiv ℝ (fun y => F (0,y)) 0 = mfderiv 𝓘(ℝ,E₄) totalModel r 0 ∧
      ∀ᶠ s in 𝓝 0, ∀ᶠ y in 𝓝 0, ∀ a b, slice (pullField G F) s y a b = rotatingParam L ht r s y a b := by
  let p := r 0
  obtain ⟨F,hF,hgerm,hJ⟩ := centered_source_germ hL r hr
  refine ⟨F,hF,hgerm.mono (fun _ h => h.1),hJ,?_⟩
  let ψ := (extChartAt totalModel p).symm
  filter_upwards [hgerm] with s hs
  have hFs : ContDiff ℝ ∞ (fun y => F (s,y)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hctr : ContMDiff totalModel totalModel ∞ (centered L p s) :=
    (sphereAct_smooth contDiff_const s).comp (sphereAct_smooth hL s)
  filter_upwards [hs.2.eventuallyEq_nhds] with y hy
  intro a b
  have he : (ψ ∘ (fun z => F (s,z))) =ᶠ[𝓝 y] centered L p s ∘ r := hy
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,E₄)) (I' := totalModel)
  rw [mfderiv_comp y ((inverseChart_smooth p).mdifferentiable (by simp) _) (hFs.contMDiff.mdifferentiable (by simp) _),
    mfderiv_comp y (hctr.mdifferentiable (by simp) _) (hr.mdifferentiable (by simp) _),
    mfderiv_eq_fderiv] at hd
  have da (v : E₄) : mfderiv 𝓘(ℝ,E₄) totalModel ψ (F (s,y)) (fderiv ℝ (fun z => F (s,z)) y v) =
      mfderiv totalModel totalModel (centered L p s) (r y) (mfderiv 𝓘(ℝ,E₄) totalModel r y v) :=
    congrArg (fun m : E₄ →L[ℝ] E₄ => m v) hd
  rw [pullField_slice hF]
  change (Cheeger.totalMetric ht).inner (ψ (F (s,y)))
    (mfderiv 𝓘(ℝ,E₄) totalModel ψ (F (s,y)) (fderiv ℝ (fun z => F (s,z)) y a))
    (mfderiv 𝓘(ℝ,E₄) totalModel ψ (F (s,y)) (fderiv ℝ (fun z => F (s,z)) y b)) = _
  rw [da a,da b,show ψ (F (s,y)) = centered L p s (r y) from he.eq_of_nhds]
  exact centered_metric hL p (r y) s _ _ ht

end Petersen.RotationExpansion
