import Petersen.CertificateRiemannRay

/-! # A global smooth representative for each curvature component germ -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Filter Topology MetricFamily Matrix RayDerivatives
open scoped ContDiff Matrix

def SmoothNear (F : ℝ → ℝ) := ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ F q

theorem SmoothNear.add {F G : ℝ → ℝ} (hf : SmoothNear F) (hg : SmoothNear G) :
    SmoothNear (fun q=>F q+G q) := (hf.and hg).mono fun _ h=>h.1.add h.2
theorem SmoothNear.sub {F G : ℝ → ℝ} (hf : SmoothNear F) (hg : SmoothNear G) :
    SmoothNear (fun q=>F q-G q) := (hf.and hg).mono fun _ h=>h.1.sub h.2
theorem SmoothNear.mul {F G : ℝ → ℝ} (hf : SmoothNear F) (hg : SmoothNear G) :
    SmoothNear (fun q=>F q*G q) := (hf.and hg).mono fun _ h=>h.1.mul h.2
theorem SmoothNear.div_const {F : ℝ → ℝ} (hf : SmoothNear F) (c : ℝ) :
    SmoothNear (fun q=>F q/c) := hf.mono fun _ h=>h.div_const c
theorem smoothNear_sum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} (h : ∀ i, SmoothNear (F i)) :
    SmoothNear (fun q=>∑ i,F i q) := (eventually_all.mpr h).mono fun _ hs=>ContDiffAt.sum fun i _=>hs i

private theorem spatial_smoothNear {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (d : Vec) (i j : Fin 4) (n : ℕ) :
    SmoothNear (spatialCoeff ax c s d i j n) := by
  have hdet : ContinuousAt (fun q=>(chartVertical ax c s d q).det) 0 := by
    unfold chartVertical blockPolynomial
    simp only [Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  filter_upwards [hdet.eventually_ne (chartVertical_zero h ax d)] with q hq
  exact (spatial_smooth (chartSchurMetric_joint_at h ax d q hq i j) n).div_const _

theorem rayRiemann_smooth_near {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (fun q=>rayRiemann ax c s q i j k l) q := by
  have hs := spatial_smoothNear h ax
  have hM (a b : Fin 4) : SmoothNear (fun q=>rayMatrix ax c s q a b) := by
    have he : (fun q=>rayMatrix ax c s q a b) = spatialCoeff ax c s 0 a b 0 := by
      funext q
      simp [spatialCoeff,coeffAt,rayMatrix]
    rw [he]
    exact hs _ _ _ _
  have hd : ContinuousAt (fun q=>(rayMatrix ax c s q).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp (continuousAt_pi.mpr fun i=>
      continuousAt_pi.mpr fun j=>(rayMatrix_smooth h ax i j).continuousAt)
  have hI (a b : Fin 4) : SmoothNear (fun q=>(rayMatrix ax c s q)⁻¹ a b) := by
    have hm := eventually_all.mpr fun i=>eventually_all.mpr (hM i)
    filter_upwards [hd.eventually_ne (rayMatrix_unit h ax).ne_zero,hm] with q hx hq
    exact matrixInverse_smoothAt hq hx a b
  have hG (a b m : Fin 4) : SmoothNear (fun q=>rayGamma ax c s q a b m) :=
    (((hs _ _ _ 1).add (hs _ _ _ 1)).sub (hs _ _ _ 1)).div_const _
  have hDD (a b m n : Fin 4) : SmoothNear (fun q=>rayDD ax c s q a b m n) :=
    (((hs _ _ _ 2).sub (hs _ _ _ 2)).sub (hs _ _ _ 2))
  have hp : SmoothNear (fun q=>rayPrincipal ax c s q i j k l) :=
    ((((hDD _ _ _ _).add (hDD _ _ _ _)).sub (hDD _ _ _ _)).sub (hDD _ _ _ _)).div_const _
  exact hp.add (smoothNear_sum fun a=>smoothNear_sum fun b=>(hI a b).mul
    (((hG _ _ _).mul (hG _ _ _)).sub ((hG _ _ _).mul (hG _ _ _))))

theorem smoothNear_extension {F : ℝ → ℝ} (h : SmoothNear F) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 0] F := by
  obtain ⟨r,hr,hrf⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun x=>b x*F x,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.closedBall (0:ℝ) r
    · exact b.contDiff.contDiffAt.mul (hrf hx)
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      rw [b.zero_of_le_dist (by exact le_of_not_ge hy),zero_mul]
  · filter_upwards [b.eventuallyEq_one] with x hx
    rw [show b x=1 from hx,one_mul]

/-- One smooth function agrees with the complete curvature germ, hence
simultaneously with every finite curvature jet at zero. -/
theorem rayRiemann_extension {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (i j k l : Fin 4) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 0] fun q=>rayRiemann ax c s q i j k l :=
  smoothNear_extension (rayRiemann_smooth_near h ax i j k l)

end Petersen.Certificate.BackgroundJets
