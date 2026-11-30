import Petersen.GaugeComparisonFixed

/-! # Plane derivatives of the first metric variation in the gauge comparison -/

noncomputable section
open scoped ContDiff
namespace Petersen.GaugeComparison
open FlatCoordinates LocalComparison

scoped instance : NormedAddCommGroup (E₄ →L[ℝ] GaugeComparison.Form) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E₄ GaugeComparison.Form _ _ _ _ _ _ (RingHom.id ℝ) _
scoped instance : NormedSpace ℝ (E₄ →L[ℝ] GaugeComparison.Form) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ E₄ GaugeComparison.Form _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _ _ _
scoped instance : NormedAddCommGroup (E₄ →L[ℝ] E₄ →L[ℝ] GaugeComparison.Form) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ E₄ (E₄ →L[ℝ] GaugeComparison.Form) _ _ _ _ _ _ (RingHom.id ℝ) _

scoped instance : NormedSpace ℝ (E₄ →L[ℝ] E₄ →L[ℝ] GaugeComparison.Form) :=
  @ContinuousLinearMap.toNormedSpace ℝ ℝ E₄ (E₄ →L[ℝ] GaugeComparison.Form) _ _ _ _ _ _ (RingHom.id ℝ) _ ℝ _ _ _

abbrev spatialField (F : Family) (s : ℝ) : E₄ → GaugeComparison.Form := fun x => F (s,x)
theorem spatial_smooth {F : Family} (hf : ContDiff ℝ ∞ F) (s : ℝ) :
    ContDiff ℝ ∞ (spatialField F s) := hf.comp (contDiff_const.prodMk contDiff_id)

theorem direction_entry {F : E₄ → GaugeComparison.Form} (hf : ContDiff ℝ ∞ F) (x a b c : E₄) :
    direction a (fun y => F y b c) x = fderiv ℝ F x a b c := by
  simpa [direction] using congrArg (fun l : E₄ →L[ℝ] ℝ => l a)
    (((hf.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
      (hasFDerivAt_const c x)).fderiv

theorem direction₂_entry {F : E₄ → GaugeComparison.Form} (hf : ContDiff ℝ ∞ F) (x a b c d : E₄) :
    direction a (direction b fun y => F y c d) x = fderiv ℝ (fderiv ℝ F) x a b c d := by
  rw [show direction b (fun y => F y c d) = fun y => fderiv ℝ F y b c d from
    funext fun y => direction_entry hf y b c d]
  simpa [direction] using congrArg (fun l : E₄ →L[ℝ] ℝ => l a)
    (((((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt.clm_apply
      (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)).clm_apply (hasFDerivAt_const d x)).fderiv

private theorem dsmooth {f : E₄ → ℝ} (hf : ContDiff ℝ ∞ f) (v : E₄) : ContDiff ℝ ∞ (direction v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- A spatial Hessian entry with three tangent slots vanishes for the gauge difference. -/
theorem hessian_entry_zero {F : Family} (hf : ContDiff ℝ ∞ F)
    {T : Submodule ℝ E₄} {Ω : Set E₄} (hΩ : IsOpen Ω) (hj : VanishingJets T Ω (slice F 0))
    {x : E₄} (hx : x ∈ Ω) (ht : x ∈ T) (a b c d : E₄)
    (habcd : (a ∈ T ∧ b ∈ T) ∨ ((a ∈ T ∨ b ∈ T) ∧ c ∈ T ∧ d ∈ T)) :
    fderiv ℝ (fderiv ℝ (spatialField F 0)) x a b c d = 0 := by
  rw [← direction₂_entry (spatial_smooth hf 0)]
  change direction a (direction b fun y => slice F 0 y c d) x = 0
  have hcd := slice_smooth hf 0 c d
  rcases habcd with ⟨ha,hb⟩ | ⟨hab,hc,hd⟩
  · exact tangential_derivative_zero hΩ ((dsmooth hcd _).differentiable (by simp))
      (fun _ hy hyt => tangential_derivative_zero hΩ (hcd.differentiable (by simp))
        (fun z hz hzt => hj.value z hz hzt c d) hy hyt hb) hx ht ha
  · have h (A B : E₄) (hA : A ∈ T) :
        direction A (direction B fun y => slice F 0 y c d) x = 0 :=
      tangential_derivative_zero hΩ ((dsmooth hcd _).differentiable (by simp))
        (fun z hz hzt => hj.tangent_pair z hz hzt c hc d hd B) hx ht hA
    rcases hab with ha|hb
    · exact h _ _ ha
    · rw [direction_comm hcd]; exact h _ _ hb

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Affine coordinate expression for a moving tangent vector. -/
def affine (a : E₄) (A : V →L[ℝ] E₄) (z : V) := a + A z
@[simp] theorem affine_zero (a : E₄) (A : V →L[ℝ] E₄) : affine a A 0 = a := by simp [affine]
@[fun_prop] theorem affine_smooth (a : E₄) (A : V →L[ℝ] E₄) : ContDiff ℝ ∞ (affine a A) :=
  contDiff_const.add A.contDiff
theorem affine_hasFDerivAt (a : E₄) (A : V →L[ℝ] E₄) (z : V) : HasFDerivAt (affine a A) A z := by
  simpa [affine] using (hasFDerivAt_const a z).add A.hasFDerivAt

private theorem four_zero {F : Family} (hf : ContDiff ℝ ∞ F)
    {T : Submodule ℝ E₄} {Ω : Set E₄} (hΩ : IsOpen Ω) (hj : VanishingJets T Ω (slice F 0))
    {x a b c d : E₄} (hx : x ∈ Ω) (ht : x ∈ T)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (A B C D : V →L[ℝ] E₄) :
    HasFDerivAt (𝕜 := ℝ) (fun z => direction (affine a A z)
      (direction (affine b B z) fun y => slice F 0 y (affine c C z) (affine d D z)) x) 0 0 := by
  let S := fderiv ℝ (fderiv ℝ (spatialField F 0)) x
  have he (z : V) := direction₂_entry (spatial_smooth hf 0) x (affine a A z) (affine b B z)
    (affine c C z) (affine d D z)
  change HasFDerivAt (𝕜 := ℝ) (fun z => direction _ (direction _ fun y => spatialField F 0 y _ _) x) 0 0
  simp_rw [he]
  have h₀ := hasFDerivAt_const (𝕜 := ℝ) S (0:V)
  have h₁ := h₀.clm_apply (G := E₄) (H := E₄ →L[ℝ] GaugeComparison.Form) (affine_hasFDerivAt a A 0)
  have h₂ := h₁.clm_apply (G := E₄) (H := GaugeComparison.Form) (affine_hasFDerivAt b B 0)
  have h₃ := h₂.clm_apply (G := E₄) (H := E₄ →L[ℝ] ℝ) (affine_hasFDerivAt c C 0)
  have h := h₃.clm_apply (G := E₄) (H := ℝ) (affine_hasFDerivAt d D 0)
  convert h using 1
  ext z
  simp only [ContinuousLinearMap.zero_apply,affine_zero,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,S]
  rw [hessian_entry_zero hf hΩ hj hx ht (A z) b c d (.inr ⟨.inr hb,hc,hd⟩),
    hessian_entry_zero hf hΩ hj hx ht a (B z) c d (.inr ⟨.inl ha,hc,hd⟩),
    hessian_entry_zero hf hΩ hj hx ht a b (C z) d (.inl ⟨ha,hb⟩),
    hessian_entry_zero hf hΩ hj hx ht a b c (D z) (.inl ⟨ha,hb⟩)]
  simp

theorem principal_plane_zero {F : Family} (hf : ContDiff ℝ ∞ F)
    {T : Submodule ℝ E₄} {Ω : Set E₄} (hΩ : IsOpen Ω) (hj : VanishingJets T Ω (slice F 0))
    {x X Y : E₄} (hx : x ∈ Ω) (ht : x ∈ T) (hX : X ∈ T) (hY : Y ∈ T)
    (A B : V →L[ℝ] E₄) : HasFDerivAt (𝕜 := ℝ)
      (fun z => principalCurvature (slice F 0) x (affine X A z) (affine Y B z)) 0 0 := by
  simpa [principalCurvature, div_eq_mul_inv] using
    (four_zero hf hΩ hj hx ht hX hY hX hY A B A B).sub
      (((four_zero hf hΩ hj hx ht hX hX hY hY A A B B).add
        (four_zero hf hΩ hj hx ht hY hY hX hX B B A A)).mul_const (2:ℝ)⁻¹)

theorem gamma_plane_smooth {F : Family} (hf : ContDiff ℝ ∞ F) (x a b c : E₄)
    (A B : V →L[ℝ] E₄) :
    ContDiff ℝ ∞ (fun z => christoffel (slice F 0) x (affine a A z) (affine b B z) c) := by
  simp only [christoffel]
  change ContDiff ℝ ∞ (fun z => (direction _ (fun y => spatialField F 0 y _ _) x +
    direction _ (fun y => spatialField F 0 y _ _) x - direction _ (fun y => spatialField F 0 y _ _) x)/2)
  simp_rw [direction_entry (spatial_smooth hf 0)]
  let R := fderiv ℝ (spatialField F 0) x
  have h (u v w : V → E₄) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) :
      ContDiff ℝ ∞ (fun z => R (u z) (v z) (w z)) :=
    ((contDiff_const.clm_apply hu).clm_apply hv).clm_apply hw
  exact (((h _ _ _ (affine_smooth _ _) (affine_smooth _ _) contDiff_const).add
    (h _ _ _ (affine_smooth _ _) (affine_smooth _ _) contDiff_const)).sub
    (h _ _ _ contDiff_const (affine_smooth _ _) (affine_smooth _ _))).div_const 2

end Petersen.GaugeComparison
