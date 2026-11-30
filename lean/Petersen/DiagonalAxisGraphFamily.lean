import Petersen.DiagonalAxisEvenCurvature
import Petersen.AngularBackgroundPlane
import Petersen.AngularChartRank
import Petersen.FamilyCurvatureRegularity
import Petersen.AmplitudeJets

/-! # Jointly smooth moving-plane curvature for all diagonal-axis amplitudes -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart FlatCoordinates Filter Topology
open GaugeComparison RotationExpansion
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total

theorem field_scale (p : T) (b : Vec) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) :
    field p b ht (q • W) 1=field p b ht W q := by
  funext x
  simp only [field,form,prescribed_scale]

theorem field_original {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) (A B q : ℝ)
    (hpos : FamilyPositive ht ⟨A,B,0,0⟩ (fun _=>⟨0,0,0,0,0,0⟩) q) (x U V : E₄) :
    field p b ht (A • ex,B • ey) q x U V =
      assembled ht ⟨A,B,0,0⟩ (fun _=>⟨0,0,0,0,0,0⟩) q (sphereParam hp x)
        (mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) x U) (mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) x V) := by
  have hf : SmoothCorrections (fun _=>⟨0,0,0,0,0,0⟩) := by constructor <;> exact contMDiff_const
  rw [←smoothTotal_assembled ht _ _ q hf hpos]
  change form (param p b x) ht _ q _ _=fullForm ht _ _ q _ _ _
  rw [←sphereParam_ambient hp x,original_axes]
  exact congrArg₂ (fun a c=>fullForm ht ⟨A,B,0,0⟩ (fun _=>⟨0,0,0,0,0,0⟩) q (sphereParam hp x) a c)
    (sphereParam_differential hp x U).symm (sphereParam_differential hp x V).symm

theorem field_zero {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) :
    field p b ht 0 1=metricField p b t := by
  have he := field_scale p b ht (0:Axes) 0
  simp only [zero_smul] at he
  rw [he]
  funext x
  apply ContinuousLinearMap.ext; intro U; apply ContinuousLinearMap.ext; intro V
  have h := field_original hp ht 0 0 0 (fun P=>vert_zero_positive ht _ P) x U V
  simp only [zero_smul,show ((0:Vec), (0:Vec))=(0:Axes) from rfl,assembled_zero] at h
  exact h.trans (actual_metric hp ht x U V).symm

private theorem bounded_axes {U : Set Axes} (hU : U ∈ 𝓝 0) :
    ∃ σ : Axes → Axes, ContDiff ℝ ∞ σ ∧ σ =ᶠ[𝓝 0] id ∧ ∀ v, σ v ∈ U := by
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  let b : ContDiffBump (0:Axes) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun v=>b v • v,b.contDiff.smul contDiff_id,
    b.eventuallyEq_one.mono (fun v h=>by simp [show b v=1 from h]),?_⟩
  intro v
  apply hball
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases h : ‖v‖≤r
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact (mul_le_mul_of_nonneg_right b.le_one (norm_nonneg v)).trans (by simpa using h)
  · have he : b v=0 := b.zero_of_le_dist (by simpa only [dist_zero_right] using (le_of_lt (lt_of_not_ge h)))
    simpa only [he,zero_smul,norm_zero] using hr.le

private theorem field_regular {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) {W : Axes}
    (hpos : Positive ht W 1) : IsUnit (metricMatrix (tensor (field p b ht W 1)) 0).det := by
  let P := param p b 0
  let F := prescribed P ht W 1
  let C := vertical P.2 F
  let M := mixed P.2 F
  let D := fderiv ℝ (param p b) 0
  have hc : Schur.StrictlyPositive C := by
    have h := hpos (sphereParam hp 0)
    simpa only [sphereParam_ambient] using h
  have hs : C.IsSymm := vertical_symm P.2 (fun X Y=>prescribed_symmetric P X Y ht W 1)
  have hB : (abBase t).IsSymm := by
    apply Matrix.IsSymm.ext; intro i j
    rw [←pair_single (abBase t) j i,←pair_single (abBase t) i j,base_pair,base_pair,dotProduct_comm]
  have hBpos : Schur.StrictlyPositive (abBase t) := by
    intro v hv
    rw [base_pair]
    exact mul_pos (by positivity) (lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun he=>hv (dotProduct_self_eq_zero.mp he.symm)))
  have hD : Function.Injective D := by
    let J : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) 0
    have hj : J.IsInvertible := sphereParam_regular hp (0:E₂)
    obtain ⟨e,he⟩ := hj
    intro u v huv
    apply e.injective
    change (e : E₄ →L[ℝ] E₄) u=(e : E₄ →L[ℝ] E₄) v
    rw [he]
    apply Cheeger.ambientD_injective (sphereParam hp 0)
    exact (sphereParam_differential hp 0 u).trans (huv.trans (sphereParam_differential hp 0 v).symm)
  apply field_matrix_regular
  · intro u v
    simp only [field,ContinuousLinearMap.bilinearComp_apply,form,assemble,blockCLM_apply]
    exact Schur.symmetric (abBase t) M C hB hs hc.isUnit_det (D u) (D v)
  · intro v hv
    simp only [field,ContinuousLinearMap.bilinearComp_apply,form,assemble,blockCLM_apply]
    exact Schur.positive (abBase t) M C hBpos hs hc (D v) (fun he=>hv (hD (he.trans (map_zero D).symm)))

/-- A single smooth curvature objective in all six amplitude coordinates
and all four plane tilts computes every original ray near zero. -/
theorem graph_family {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) :
    ∃ u : Axes × E₄ → ℝ,ContDiff ℝ ∞ u ∧ ∀ᶠ W in 𝓝 (0:Axes),∀ v,u (W,v)=graph p b ht W 1 v := by
  obtain ⟨σ,hσ,hid,hpos⟩ := bounded_axes (U:={W | Positive ht W 1}) (eventually_axes_positive ht)
  let G := fun z : Axes × E₄=>field p b ht (σ z.1) 1 z.2
  have hG : ContDiff ℝ ∞ G := by
    let F := fun z : Axes × E₄=>form (param p b z.2) ht (σ z.1) 1
    have hF : ContDiff ℝ ∞ F := by
      apply contDiff_iff_contDiffAt.mpr; intro z
      have hd := ((hpos z.1) (sphereParam hp z.2)).isUnit_det.ne_zero
      simp only [sphereParam_ambient] at hd
      exact contMDiffAt_iff_contDiffAt.mp (form_smoothAt ht ((param_smooth p b).comp contDiff_snd).contMDiff
        (hσ.comp contDiff_fst).contMDiff contMDiff_const z hd)
    have hd (v : E₄) : ContDiff ℝ ∞ (fun z : Axes × E₄=>fderiv ℝ (param p b) z.2 v) :=
      (((param_smooth p b).fderiv_right (m:=∞) (by simp)).comp contDiff_snd).clm_apply (contDiff_const (c:=v))
    apply (contDiff_clm_apply_iff (𝕜:=ℝ)).mpr; intro U
    apply (contDiff_clm_apply_iff (𝕜:=ℝ)).mpr; intro V
    exact (hF.clm_apply (hd U)).clm_apply (hd V)
  let u := fun z : Axes × E₄=>graph p b ht (σ z.1) 1 z.2
  refine ⟨u,contDiff_iff_contDiffAt.mpr (fun z=>?_),?_⟩
  · exact curvature_parameters hG contDiff_fst contDiff_const (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd))
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)) z (field_regular hp ht (hpos z.1)).ne_zero
  · filter_upwards [hid] with W hW v
    change graph p b ht (σ W) 1 v=_
    rw [show σ W=W from hW]

end Petersen.DiagonalAxes
