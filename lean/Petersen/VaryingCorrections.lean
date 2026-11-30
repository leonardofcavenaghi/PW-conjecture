import Petersen.TimeDeformation
import Petersen.AmplitudeDeformation
import Petersen.LatitudeMovingMinimum

/-! # Realizing jointly varying amplitudes and correction functions -/

noncomputable section
namespace Petersen.MetricFamily
open Manifold Perturbation GaugeComparison Filter Topology Set Metric
open scoped ContDiff Matrix
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100
set_option maxHeartbeats 1500000
local notation "V" => Background.Vec
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {t : A → ℝ} (ht : ∀ v, 0<t v) (hτ : ContDiff ℝ ∞ t)
  {w : A → AmplitudeSpace} (hw : ContDiff ℝ ∞ w)
  {F : A → Total → CorrectionValues}
  (hF : SmoothCorrectionValues (𝓘(ℝ,A).prod totalModel) (Function.uncurry F))

include hF in
private theorem corrections_on_slice (v : A) : SmoothCorrections (F v) := by
  have h : ContMDiff totalModel (𝓘(ℝ,A).prod totalModel) ∞ (fun p : Total => (v,p)) := contMDiff_const.prodMk contMDiff_id
  exact ⟨hF.faa.comp h,hF.fbb.comp h,hF.fab.comp h,hF.ad.comp h,hF.bd.comp h,hF.chi.comp h⟩

include hτ hw hF

private theorem positive_near_inputs (hw₀ : w 0=0) (hχ : ∀ p, (F 0 p).chi=0) :
    ∀ᶠ v : A in 𝓝 0, FamilyPositive (ht v) (amplitudes (w v)) (F v) 1 := by
  let C (z : A × (Total × V)) := vertMatrix (ht z.1) (amplitudes (w z.1)) (F z.1) 1 z.2.1
  let E (z : A × (Total × V)) := Schur.pair (C z) z.2.2 z.2.2
  have hC : Continuous C := by
    apply continuous_matrix
    intro i j
    let I := 𝓘(ℝ,A).prod (totalModel.prod 𝓘(ℝ,V))
    have h₁ : ContMDiff I 𝓘(ℝ,A) ∞ (fun m : A × (Total × V) => m.1) := contMDiff_fst
    have h₂ : SmoothFn I (fun m : A × (Total × V) => w m.1) :=
      hw.contMDiff.comp h₁
    have htime : SmoothFn I (fun m : A × (Total × V) => t m.1) :=
      hτ.contMDiff.comp h₁
    have hP : ContMDiff I totalModel ∞ (fun m : A × (Total × V) => m.2.1) :=
      contMDiff_fst.comp contMDiff_snd
    have ha := amplitude_components (I:=I) h₂
    have hq : SmoothFn I (fun _ : A × (Total × V) => (1:ℝ)) := contMDiff_const
    have hmap := h₁.prodMk hP
    exact (vertical_varying (I:=I) (fun m : A × (Total × V) => ht m.1) htime hq ha hP
      (F:=fun m => F m.1) ⟨hF.faa.comp hmap,hF.fbb.comp hmap,hF.fab.comp hmap,
        hF.ad.comp hmap,hF.bd.comp hmap,hF.chi.comp hmap⟩ i j).continuous
  have hc : Continuous E := by
    unfold E Schur.pair
    fun_prop
  let K := (univ : Set Total) ×ˢ Metric.sphere (0:V) 1
  have hK : IsCompact K := isCompact_univ.prod (isCompact_sphere _ _)
  have hp : ∀ᶠ v : A in 𝓝 0, ∀ y ∈ K, 0 < E (v,y) := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    apply (isOpen_lt continuous_const hc).mem_nhds
    change 0 < Schur.pair (vertMatrix (ht 0) (amplitudes (w 0)) (F 0) 1 y.1) _ _
    rw [hw₀,vert_zero_amplitudes _ hχ]
    exact vert_zero_positive _ _ _ _ fun he => by
      change y.2=0 at he
      have h := hy.2
      simp [he] at h
  filter_upwards [hp] with v hv p k hk
  have hn := norm_pos_iff.mpr hk
  have h := hv (p,‖k‖⁻¹ • k) ⟨mem_univ _,by simp [norm_smul,inv_mul_cancel₀ hn.ne']⟩
  change 0 < (‖k‖⁻¹ • k) ⬝ᵥ _ *ᵥ (‖k‖⁻¹ • k) at h
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (inv_nonneg.mpr hn.le)) (inv_nonneg.mpr hn.le)

private theorem inputs_chart
    {σ : A → A} (hσ : ContDiff ℝ ∞ σ)
    (hp : ∀ v, FamilyPositive (ht (σ v)) (amplitudes (w (σ v))) (F (σ v)) 1) :
    CompactPlanes.ChartsRegular (fun v => smoothTotal (ht (σ v)) (amplitudes (w (σ v))) (F (σ v)) 1 (corrections_on_slice hF _) (hp v)) := by
  intro r hr
  let P := Cheeger.ambientPoint ∘ r
  have hP : ContDiff ℝ ∞ P := contMDiff_iff_contDiff.mp (Cheeger.ambientPoint_smooth.comp hr)
  let D := fderiv ℝ P
  have hD : ContDiff ℝ ∞ D := hP.fderiv_right (m:=∞) (by simp)
  let B (z : A × E₄) := fullForm (ht (σ z.1)) (amplitudes (w (σ z.1))) (F (σ z.1)) 1 (r z.2)
  have hB : ContDiff ℝ ∞ B := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    apply contMDiffAt_iff_contDiffAt.mp
    let I := 𝓘(ℝ,A × E₄)
    have hpar : SmoothFn I (fun z : A × E₄ => σ z.1) := (hσ.comp contDiff_fst).contMDiff
    have htime : SmoothFn I (fun m : A × E₄ => t (σ m.1)) :=
      hτ.contMDiff.comp hpar
    have hamp : SmoothFn I (fun m : A × E₄ => w (σ m.1)) :=
      hw.contMDiff.comp hpar
    have hfix : SmoothFn I (fun _ : A × E₄ => (1:ℝ)) := contMDiff_const
    have hpoint : ContMDiff I totalModel ∞ (fun m : A × E₄ => r m.2) := hr.comp contDiff_snd.contMDiff
    have ha := amplitude_components (I:=I) hamp
    have hmap := hpar.prodMk hpoint
    exact fullForm_varying (I:=I) (fun m : A × E₄ => ht (σ m.1))
      htime hfix ha hpoint (F:=fun m => F (σ m.1))
      ⟨hF.faa.comp hmap,hF.fbb.comp hmap,hF.fab.comp hmap,hF.ad.comp hmap,hF.bd.comp hmap,hF.chi.comp hmap⟩ z ((hp _ _).isUnit_det.ne_zero)
  refine ⟨fun z => (B z).bilinearComp (D z.2) (D z.2),?_,?_⟩
  · apply contDiff_clm_apply_iff.mpr
    intro v
    apply contDiff_clm_apply_iff.mpr
    intro w
    exact (hB.clm_apply ((hD.comp contDiff_snd).clm_apply (contDiff_const (c:=v)))).clm_apply
      ((hD.comp contDiff_snd).clm_apply (contDiff_const (c:=w)))
  · intro q
    funext x v w
    have he := mfderiv_comp x (Cheeger.ambientPoint_smooth.mdifferentiable (by simp) (r x))
      (hr.mdifferentiable (by simp) x)
    rw [mfderiv_eq_fderiv,Cheeger.ambientD_eq] at he
    change B (q,x) (D x v) (D x w) = _
    rw [show D x = (Cheeger.ambientD (r x)).comp (mfderiv 𝓘(ℝ,E₄) totalModel r x) from he]
    rfl

/-- At zero amplitudes and zero cubic input the complete prescribed Schur
construction extends to a genuine submersion family jointly in all inputs. -/
theorem varying_corrections_deformation (hw₀ : w 0=0) (hχ : ∀ p, (F 0 p).chi=0) :
    ∃ (g : A → TotalMetric) (b : A → BaseMetric),
      (∀ v, ProjectionSubmersion (g v) (b v)) ∧ CompactPlanes.ChartsRegular g ∧
      (∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric (ht 0)).inner p X Y) ∧
      ∀ᶠ v in 𝓝 0, ∀ p X Y, (g v).inner p X Y=assembled (ht v) (amplitudes (w v)) (F v) 1 p X Y := by
  obtain ⟨σ,hσ,hid,hp⟩ := bounded_parameters (U:={v | FamilyPositive (ht v) (amplitudes (w v)) (F v) 1})
    (positive_near_inputs ht hτ hw hF hw₀ hχ)
  let g (v : A) := smoothTotal (ht (σ v)) (amplitudes (w (σ v))) (F (σ v)) 1 (corrections_on_slice hF _) (hp v)
  have he : ∀ᶠ v in 𝓝 0, ∀ p X Y, (g v).inner p X Y =
      assembled (ht v) (amplitudes (w v)) (F v) 1 p X Y := by
    filter_upwards [hid] with v hv p X Y
    exact (smoothTotal_assembled _ _ _ _ (corrections_on_slice hF _) _ p X Y).trans
      (congrArg (fun u => assembled (ht u) (amplitudes (w u)) (F u) 1 p X Y) hv)
  refine ⟨g,fun v => smoothBase (ht (σ v)) (amplitudes (w (σ v))) 1,
    fun v => smooth_projection _ _ _ _ (corrections_on_slice hF _) (hp v),
    inputs_chart ht hτ hw hF hσ hp,?_,he⟩
  intro p X Y
  have e := he.self_of_nhds p X Y
  rw [hw₀,←zero_smul ℝ (0:AmplitudeSpace),assembled_amplitude_smul _ _ hχ,one_mul,assembled_zero] at e
  exact e

end Petersen.MetricFamily
