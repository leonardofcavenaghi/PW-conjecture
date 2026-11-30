import Petersen.LatitudePlaneCoverage

/-! # A compact domain for sectional curvature and uniform positivity off the zero set -/

noncomputable section
namespace Petersen.CompactPlanes
open Background Matrix Filter Set Topology Metric
open scoped Matrix ContDiff
abbrev Data := Background.LatitudeSlice.FrameData

/-- A pair of sphere points with a round-orthonormal pair of tangent
covectors. The half-cometric converts them to directions of the true plane. -/
def frames : Set Data := {f | lengthSq f.1.1=1 ∧ lengthSq f.1.2=1 ∧
  tangent f.1 f.2.1 ∧ tangent f.1 f.2.2 ∧
  round f.2.1 f.2.1=1 ∧ round f.2.2 f.2.2=1 ∧ round f.2.1 f.2.2=0}

abbrev Frame := ↥frames

private theorem dot_cont {Z : Type*} [TopologicalSpace Z] {f g : Z → Vec} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => f z ⬝ᵥ g z) := (Cheeger.dotB.continuous.comp hf).clm_apply hg

attribute [local fun_prop] dot_cont

private theorem frames_closed : IsClosed frames := by
  unfold frames lengthSq tangent Background.round
  simp only [Set.setOf_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_eq <;> fun_prop

private theorem norm_le {v : Vec} (h : lengthSq v ≤ 1) : ‖v‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have he : v i*v i ≤ lengthSq v := Finset.single_le_sum (f:=fun j : Fin 3 => v j*v j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith only [he,h,sq_nonneg (v i+1)],by nlinarith only [he,h,sq_nonneg (v i-1)]⟩

theorem frames_compact : IsCompact frames := by
  apply (isCompact_closedBall (0:Data) 1).of_isClosed_subset frames_closed
  rintro ⟨p,x,y⟩ ⟨hp,hq,_,_,hx,hy,_⟩
  have hb (u : Background.Total) (hu : Background.round u u=1) : ‖u‖≤1 := by
    change lengthSq u.1+lengthSq u.2=1 at hu
    exact max_le (norm_le (by linarith only [hu,lengthSq_nonneg u.2]))
      (norm_le (by linarith only [hu,lengthSq_nonneg u.1]))
  rw [Metric.mem_closedBall,dist_zero_right]
  exact max_le (max_le (norm_le hp.le) (norm_le hq.le)) (max_le (hb x hx) (hb y hy))

instance : CompactSpace Frame := isCompact_iff_compactSpace.mp frames_compact

private def ofUnit (v : Vec) (hv : lengthSq v=1) : Sphere₂ :=
  ⟨Cheeger.coords.symm v, by
    have h : inner ℝ (Cheeger.coords.symm v) (Cheeger.coords.symm v) = 1 := by
      simpa only [Cheeger.inner_coords,Cheeger.coords.apply_symm_apply] using hv
    rw [real_inner_self_eq_norm_sq] at h
    rw [mem_sphere_zero_iff_norm]
    nlinarith only [h,norm_nonneg (Cheeger.coords.symm v)]⟩

def base (f : Frame) : Petersen.Total := (ofUnit f.1.1.1 f.2.1,ofUnit f.1.1.2 f.2.2.1)

theorem base_ambient (f : Frame) : Cheeger.ambientPoint (base f)=f.1.1 :=
  Prod.ext (Cheeger.coords.apply_symm_apply _) (Cheeger.coords.apply_symm_apply _)

def first {t : ℝ} (ht : 0<t) (f : Frame) : E₄ :=
  LatitudeSlice.liftCovector ht (base f) f.1.2.1 (base_ambient f ▸ f.2.2.2.1)

def second {t : ℝ} (ht : 0<t) (f : Frame) : E₄ :=
  LatitudeSlice.liftCovector ht (base f) f.1.2.2 (base_ambient f ▸ f.2.2.2.2.1)

theorem first_flat {t : ℝ} (ht : 0<t) (f : Frame) : BackgroundTime.flatVector ht (base f) (first ht f)=f.1.2.1 :=
  LatitudeSlice.liftCovector_spec ht _ _ _

theorem second_flat {t : ℝ} (ht : 0<t) (f : Frame) : BackgroundTime.flatVector ht (base f) (second ht f)=f.1.2.2 :=
  LatitudeSlice.liftCovector_spec ht _ _ _

def numerator {t : ℝ} (ht : 0<t) (g : TotalMetric) (f : Frame) : ℝ :=
  curvatureNumerator g (base f) (first ht f) (second ht f)

def zeroSet : Set Frame := {f | bracketEnergy f.1.1 f.1.2.1 f.1.2.2 (1/4)=0}

theorem background_zero_iff {t : ℝ} (ht : 0<t) (f : Frame) :
    numerator ht (Cheeger.totalMetric ht) f=0 ↔ f ∈ zeroSet := by
  unfold numerator
  rw [(BackgroundTime.intrinsic_bracketEnergy ht _ _ _).2,first_flat,second_flat,base_ambient]
  exact (bracketEnergy_zero_iff _ _ _ (by positivity)).trans (bracketEnergy_zero_iff _ _ _ (by norm_num : (0:ℝ)<1/4)).symm

theorem background_continuous {t : ℝ} (ht : 0<t) : Continuous (numerator ht (Cheeger.totalMetric ht)) := by
  rw [continuous_iff_continuousAt]
  intro f
  have he : numerator ht (Cheeger.totalMetric ht) = fun v : Frame =>
      BackgroundTime.ambientNumerator (1+t⁻¹) v.1.1 v.1.2.1 v.1.2.2 := by
    funext v
    rw [numerator,BackgroundTime.intrinsic_eq_ambient_time,base_ambient,first_flat,second_flat]
  rw [he]
  have hc := BackgroundTime.ambientNumerator_smooth (z:=f.val) (a:=fun _ : Data => 1+t⁻¹)
    (p:=fun v : Data => v.1) (x:=fun v : Data => v.2.1) (y:=fun v : Data => v.2.2)
    contDiffAt_const contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd (by linarith [inv_pos.mpr ht]) f.2.1 f.2.2.1
  exact hc.continuousAt.comp continuous_subtype_val.continuousAt

theorem zeroSet_closed : IsClosed zeroSet := by
  have he : zeroSet=(numerator (by norm_num : (0:ℝ)<1) (Cheeger.totalMetric (t:=1) (by norm_num))) ⁻¹' {0} :=
    Set.ext fun f => (background_zero_iff _ f).symm
  rw [he]
  exact isClosed_singleton.preimage (background_continuous _)

/-- Every open neighborhood of the zero set has a strictly positive uniform
background curvature margin on its compact complement. -/
theorem positive_margin {t : ℝ} (ht : 0<t) {U : Set Frame} (ho : IsOpen U) (hz : zeroSet ⊆ U) :
    ∃ ε > (0:ℝ), ∀ f ∉ U, ε ≤ numerator ht (Cheeger.totalMetric ht) f := by
  by_cases he : Uᶜ.Nonempty
  · obtain ⟨v,hv,hmin⟩ := ho.isClosed_compl.isCompact.exists_isMinOn he (background_continuous ht).continuousOn
    have hpos := BackgroundTime.intrinsic_nonneg ht (base v) (first ht v) (second ht v)
    have hn : numerator ht (Cheeger.totalMetric ht) v ≠ 0 := fun H => hv (hz ((background_zero_iff ht v).mp H))
    exact ⟨_,lt_of_le_of_ne hpos hn.symm,fun f hf => hmin hf⟩
  · exact ⟨1,zero_lt_one,fun f hf => (he ⟨f,hf⟩).elim⟩

/-- Positivity away from the flat planes persists under every jointly continuous
perturbation of their curvature values. Continuity is required only at points
of the compact complement at the initial parameter. -/
theorem positive_persists {Z : Type*} [TopologicalSpace Z] {s₀ : Z} {t : ℝ} (ht : 0<t)
    {U : Set Frame} (ho : IsOpen U) (hz : zeroSet ⊆ U) (u : Z × Frame → ℝ)
    (h₀ : ∀ f ∉ U, u (s₀,f)=numerator ht (Cheeger.totalMetric ht) f)
    (hc : ∀ f ∉ U, ContinuousAt u (s₀,f)) :
    ∃ ε > (0:ℝ), ∀ᶠ s in 𝓝 s₀, ∀ f ∉ U, ε ≤ u (s,f) := by
  obtain ⟨δ,hδ,hmin⟩ := positive_margin ht ho hz
  refine ⟨δ/2,half_pos hδ,?_⟩
  apply ho.isClosed_compl.isCompact.eventually_forall_of_forall_eventually
  intro f hf
  have h : δ/2 < u (s₀,f) := by rw [h₀ f hf]; linarith only [hδ,hmin f hf]
  have H : ∀ᶠ y in 𝓝 (s₀,f), δ/2 < u y := (hc f hf) (lt_mem_nhds h)
  exact H.mono fun _ he => he.le

end Petersen.CompactPlanes
