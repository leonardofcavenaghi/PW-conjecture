import Petersen.AngularGraphMinimum
import Petersen.FixedLatitudeMinimum
import Petersen.DirectionalJetRegularity
import Petersen.AmplitudeDeformation

/-! # Smoothness of angular graph minima in independent metric and tilt parameters -/

noncomputable section
open Filter Topology Matrix Metric Set
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation FlatCoordinates Background Antipodal MetricFamily
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
local notation "T" => Background.Total

def parameterMinimum (F : A × E₄ → Form) (r : ℝ) (a : A) : ℝ := sInf
  ((fun n : E₄=>coordinateCurvature (parameterSlice F a) 0 (longitudeX,n.1) (longitudeY,n.2)) '' closedBall 0 r)

/-- All parameters of a smooth metric field, including independent changes of its
background angular chart, share a smooth local minimizing value near a generic flag. -/
theorem parameter_minimum_smooth {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (hgen : (P.1 ⬝ᵥ P.2)^2<1)
    {F : A × E₄ → Form} (hF : ContDiff ℝ ∞ F) (h₀ : parameterSlice F 0=tensor (metricField P b t)) :
    ∃ r : ℝ,0<r ∧ ∃ m : A → ℝ,ContDiff ℝ ∞ m ∧ parameterMinimum F r =ᶠ[𝓝 0] m := by
  have hM : Continuous (fun a=> (metricMatrix (parameterSlice F a) 0).det) := by
    apply Continuous.matrix_det; apply continuous_matrix; intro i j
    exact ((((hF.comp (contDiff_id.prodMk (contDiff_const (c:=(0:E₄))))).clm_apply (contDiff_const (c:=coordBasis i))).clm_apply (contDiff_const (c:=coordBasis j))).continuous)
  have hdet : (metricMatrix (parameterSlice F 0) 0).det ≠ 0 := h₀ ▸ (angular_regular hp ht).ne_zero
  obtain ⟨σ,hσ,hid,hpos⟩ := bounded_parameters (U:={a | (metricMatrix (parameterSlice F a) 0).det≠0}) (hM.continuousAt.eventually_ne hdet)
  let u (z : A × E₄) := coordinateCurvature (parameterSlice F (σ z.1)) 0 (longitudeX,z.2.1) (longitudeY,z.2.2)
  have hu : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.mpr (fun z=> curvature_parameters hF (hσ.comp contDiff_fst) contDiff_const
    (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd)) (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)) z (hpos _))
  have hbase (n : E₄) : u (0,n)=normalGraph (metricField P b t) 0 longitudeX longitudeY n := by
    change coordinateCurvature (parameterSlice F (σ 0)) _ _ _=_
    rw [show σ 0=0 from hid.self_of_nhds,h₀]; rfl
  let hg:=DiagonalAxes.background_growth hp ht hgen
  have hstrict : ∀ᶠ z in 𝓝 (0:E₄),z≠0 → u (0,0)<u (0,z) := by simpa only [hbase] using hg.strict
  have hm : IsLocalMin (fun n=>u (0,n)) 0 := hstrict.mono fun z h=>by
    rcases eq_or_ne z 0 with rfl | hn; exact le_rfl; exact (h hn).le
  have hH := normalHessian_invertible_of_growth hu 0 fun n hn=>by simpa only [hbase] using hg.quadratic n hn
  obtain ⟨φ,hφ,hφ₀,hstat⟩ := FixedLatitude.smooth_stationary_representative hu 0 ((normalDifferential_eq hu _ _).trans hm.fderiv_eq_zero) hH
  obtain ⟨ψ,r,hr,hψ₀,hψ,hmin⟩ := smooth_normal_minimum hu 0 hstrict hH
  have hψt : Tendsto (fun a=>(a,ψ a)) (𝓝 0) (𝓝 (0,0)) := by simpa only [id_eq,hψ₀] using (continuousAt_id.prodMk hψ.continuousAt).tendsto
  refine ⟨r,hr,fun a=>u (a,φ a),hu.comp (contDiff_id.prodMk hφ),?_⟩
  filter_upwards [hid,hmin,hψt.eventually hstat] with a ha ⟨hb,hm⟩ hs
  have hφψ : φ a=ψ a := hs.mp ((normalDifferential_eq hu _ _).trans (hm.isLocalMin (closedBall_mem_nhds_of_mem hb)).fderiv_eq_zero)
  rw [hφψ]
  change sInf ((fun n : E₄ => coordinateCurvature (parameterSlice F a) 0 (longitudeX,n.1) (longitudeY,n.2)) '' closedBall 0 r)=_
  have hu' (n : E₄) : coordinateCurvature (parameterSlice F a) 0 (longitudeX,n.1) (longitudeY,n.2)=u (a,n) := by
    change _=coordinateCurvature (parameterSlice F (σ a)) _ _ _; rw [show σ a=a from ha]
  simp only [hu']
  exact IsLeast.csInf_eq ⟨⟨_,ball_subset_closedBall hb,rfl⟩,fun _ ⟨n,hn,e⟩=>e ▸ hm hn⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- For each small tilt the full second graph jet is smooth jointly in that tilt and
the weights of the linearized field. The normal graph radius stays fixed. -/
theorem parameter_quadratic_smooth {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (hgen : (P.1 ⬝ᵥ P.2)^2<1)
    {F : (ℝ × V) × E₄ → Form} (hF : ContDiff ℝ ∞ F) (h₀ : parameterSlice F 0=tensor (metricField P b t)) :
    ∃ r : ℝ,0<r ∧ ∃ Q : ℝ × V → ℝ,ContDiff ℝ ∞ Q ∧ ∀ᶠ u in 𝓝 (0:ℝ),∀ W : V,
      iteratedDeriv 2 (fun s : ℝ=>parameterMinimum F r (u,s • W)) 0/2=Q (u,W) := by
  obtain ⟨r,hr,m,hm,he⟩:=parameter_minimum_smooth hp ht hgen hF h₀
  let Z:=ℝ × V
  let T₂:=fderiv ℝ (fderiv ℝ m)
  let Q (z : ℝ × V):=T₂ (z.1,0) (0,z.2) (0,z.2)/2
  have hT : ContDiff ℝ ∞ T₂ := (hm.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)
  have hQ : ContDiff ℝ ∞ Q := (((hT.comp (contDiff_fst.prodMk contDiff_const)).clm_apply (contDiff_const.prodMk contDiff_snd)).clm_apply
    (contDiff_const.prodMk contDiff_snd)).div_const 2
  refine ⟨r,hr,Q,hQ,?_⟩
  have hrad : Tendsto (fun u : ℝ=>(u,(0:V))) (𝓝 0) (𝓝 0) := (continuous_id.prodMk continuous_const).tendsto _
  filter_upwards [hrad.eventually he.eventually_nhds] with u hu W
  have hline : Tendsto (fun s : ℝ=>(u,s • W)) (𝓝 0) (𝓝 (u,0)) := by
    simpa using (continuous_const.prodMk (continuous_id.smul (continuous_const (y:=W)))).tendsto (0:ℝ)
  have he' : (fun s : ℝ=>parameterMinimum F r (u,s • W)) =ᶠ[𝓝 0] fun s=>m (u,s • W) := hline.eventually hu
  have h := ray_derivative_at 2 (hm.of_le (by decide)).contDiffAt ((0,W):ℝ × V) (a:=(u,0))
  simpa only [he'.iteratedDeriv_eq 2,Q,T₂,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,zero_add,iteratedFDeriv_two_apply] using congrArg (·/2) h

end Petersen.GaugeComparison
