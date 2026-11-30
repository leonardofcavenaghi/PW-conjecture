import Petersen.CompactPlaneReduction
import Petersen.LatitudeSliceCoordinates

/-! # Uniform neighborhoods of all flat planes covered by small latitude slices -/

noncomputable section
open Filter Topology Set Submodule Matrix
open scoped Matrix
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice

/-- Transfer coefficients in a fixed orthonormal two-frame to any other
orthonormal two-frame by the round inner products. -/
private def transfer (f₀ f : Frame) : Background.Total →ₗ[ℝ] Background.Total :=
  (Cheeger.roundB f₀.val.2.1).toLinearMap.smulRight f.val.2.1 +
  (Cheeger.roundB f₀.val.2.2).toLinearMap.smulRight f.val.2.2

private theorem transfer_basis (f₀ f : Frame) :
    transfer f₀ f f₀.val.2.1=f.val.2.1 ∧ transfer f₀ f f₀.val.2.2=f.val.2.2 := by
  let x := f₀.val.2.1
  let y := f₀.val.2.2
  have hxx : Background.round x x=1 := f₀.2.2.2.2.2.1
  have hyy : Background.round y y=1 := f₀.2.2.2.2.2.2.1
  have hxy : Background.round x y=0 := f₀.2.2.2.2.2.2.2
  have hyx : Background.round y x=0 := by
    simpa only [Background.round,dotProduct_comm y.1 x.1,dotProduct_comm y.2 x.2] using hxy
  change Background.round x x • f.val.2.1 + Background.round y x • f.val.2.2 = _ ∧
    Background.round x y • f.val.2.1 + Background.round y y • f.val.2.2 = _
  simp [hxx,hyy,hxy,hyx]

private theorem transfer_tangent (f₀ f : Frame) (w : Background.Total) :
    tangent f.val.1 (transfer f₀ f w) := by
  obtain ⟨hx,hy⟩ := f.2.2.2.1
  obtain ⟨hx',hy'⟩ := f.2.2.2.2.1
  change tangent _ (Background.round f₀.val.2.1 w • f.val.2.1 + Background.round f₀.val.2.2 w • f.val.2.2)
  simp [tangent,dotProduct_add,dotProduct_smul,hx,hy,hx',hy']

private theorem transfer_cont (f₀ : Frame) (w : Background.Total) : Continuous (fun f => transfer f₀ f w) := by
  change Continuous (fun f : Frame => Background.round f₀.val.2.1 w • f.val.2.1 + Background.round f₀.val.2.2 w • f.val.2.2)
  fun_prop

/-- Any flat compact frame can be continuously recentered at a rotated
standard frame. This operation preserves the base and the tangent plane
at every neighboring frame, independently of the angular basis chosen at the center. -/
theorem recenter_hemisphere {f₀ : Frame} (hz : f₀∈zeroSet) :
    ∃ (S : Axes) (c s : ℝ) (H : Frame → FrameData), 0≤S.b ⬝ᵥ north ∧ c^2+s^2=1 ∧ Continuous H ∧
      H f₀ = frameChange S.rotation (centerFrame c s) ∧ ∀ f, (H f).1=f.val.1 ∧
      tangent (H f).1 (H f).2.1 ∧ tangent (H f).1 (H f).2.2 ∧
      span ℝ {(H f).2.1,(H f).2.2}=span ℝ {f.val.2.1,f.val.2.2} := by
  let ht : (0:ℝ)<1 := zero_lt_one
  obtain ⟨S,c,s,hn,h,U,V,h₀,hS⟩ := flat_frame_representative_hemisphere ht (base f₀)
    (first ht f₀) (second ht f₀) (plane_independent ht f₀) ((background_zero_iff ht f₀).mpr hz)
  let d := frameChange S.rotation (centerFrame c s)
  let D : E₄ →ₗ[ℝ] Background.Total := (cometricEquiv (Cheeger.ambientPoint (base f₀)) ht).symm.toLinearMap.comp (Cheeger.ambientD (base f₀)).toLinearMap
  have hD (x : E₄) : D x=BackgroundTime.flatVector ht (base f₀) x := rfl
  have hB := congrArg (Submodule.map D) hS
  simp only [Submodule.map_span,Set.image_pair,hD,first_flat,second_flat] at hB
  have hd : d=(f₀.val.1,BackgroundTime.flatVector ht (base f₀) U,BackgroundTime.flatVector ht (base f₀) V) :=
    h₀.trans (by rw [base_ambient])
  have hspan : span ℝ {d.2.1,d.2.2}=span ℝ {f₀.val.2.1,f₀.val.2.2} := by rw [hd]; exact hB
  have fix {w : Background.Total} (hw : w∈span ℝ {f₀.val.2.1,f₀.val.2.2}) : transfer f₀ f₀ w=w := by
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp hw
    simp [(transfer_basis f₀ f₀).1,(transfer_basis f₀ f₀).2]
  let H := fun f : Frame => (f.val.1,transfer f₀ f d.2.1,transfer f₀ f d.2.2)
  refine ⟨S,c,s,H,hn,h,continuous_subtype_val.fst.prodMk ((transfer_cont f₀ _).prodMk (transfer_cont f₀ _)),?_,?_⟩
  · change (f₀.val.1,transfer f₀ f₀ d.2.1,transfer f₀ f₀ d.2.2)=d
    exact Prod.ext (congrArg Prod.fst hd).symm (Prod.ext (fix (hspan ▸ subset_span (by simp)))
      (fix (hspan ▸ subset_span (by simp))))
  · intro f
    refine ⟨rfl,transfer_tangent ..,transfer_tangent ..,?_⟩
    have hm := congrArg (Submodule.map (transfer f₀ f)) hspan
    simpa only [Submodule.map_span,Set.image_pair,(transfer_basis f₀ f).1,(transfer_basis f₀ f).2] using hm

theorem recenter_oriented {f₀ : Frame} (hz : f₀∈zeroSet) :
    ∃ (S : Axes) (c s : ℝ) (H : Frame → FrameData), c^2+s^2=1 ∧ Continuous H ∧
      H f₀ = frameChange S.rotation (centerFrame c s) ∧ ∀ f, (H f).1=f.val.1 ∧
      tangent (H f).1 (H f).2.1 ∧ tangent (H f).1 (H f).2.2 ∧
      span ℝ {(H f).2.1,(H f).2.2}=span ℝ {f.val.2.1,f.val.2.2} := by
  obtain ⟨F,c,s,H,_,h,he⟩:=recenter_hemisphere hz
  exact ⟨F,c,s,H,h,he⟩

theorem recenter {f₀ : Frame} (hz : f₀∈zeroSet) :
    ∃ (S : Orthogonal) (c s : ℝ) (H : Frame → FrameData), c^2+s^2=1 ∧ Continuous H ∧
      H f₀ = frameChange S (centerFrame c s) ∧ ∀ f, (H f).1=f.val.1 ∧
      tangent (H f).1 (H f).2.1 ∧ tangent (H f).1 (H f).2.2 ∧
      span ℝ {(H f).2.1,(H f).2.2}=span ℝ {f.val.2.1,f.val.2.2} := by
  obtain ⟨F,c,s,H,h,he⟩:=recenter_oriented hz
  exact ⟨F.rotation,c,s,H,h,he⟩

/-- An intrinsic compact-frame plane is realized by a rotated latitude slice. -/
def IsSlice {t : ℝ} (ht : 0<t) (f : Frame) (R : Orthogonal) {c s : ℝ} (h : c^2+s^2=1) (z : Normal) : Prop :=
  totalMap R (sphereBase h z)=base f ∧
    span ℝ {tangentChange R (sphereBase h z) (timeFrame ht h z).1,
      tangentChange R (sphereBase h z) (timeFrame ht h z).2} = span ℝ {first ht f,second ht f}

private theorem isSlice_of_ambient {t : ℝ} (ht : 0<t) (f : Frame) (R : Orthogonal) {c s : ℝ} (h : c^2+s^2=1)
    (z : Normal) (hp : ambientTotal R (point c s (horizontal (z 0)) (height (z 0)))=f.val.1)
    (hs : span ℝ {ambientTotal R (LatitudeSlice.first c s (horizontal (z 0)) (height (z 0)) (z 2)),
      ambientTotal R (LatitudeSlice.second c s (horizontal (z 0)) (height (z 0)) (z 1) (z 3))} =
      span ℝ {f.val.2.1,f.val.2.2}) : IsSlice ht f R h z := by
  have he : totalMap R (sphereBase h z)=base f := ambientPoint_injective (by
    rw [ambient_totalMap,sphereBase_ambient,base_ambient]; exact hp)
  refine ⟨he,?_⟩
  let p := sphereBase h z
  let D : E₄ →ₗ[ℝ] Background.Total := (cometricEquiv (Cheeger.ambientPoint (base f)) ht).symm.toLinearMap.comp
    (Cheeger.ambientD (base f)).toLinearMap
  have hD : Function.Injective D := (cometricEquiv _ ht).symm.injective.comp (Cheeger.ambientD_injective _)
  have hd (x : E₄) : D x=BackgroundTime.flatVector ht (base f) x := rfl
  apply Submodule.map_injective_of_injective hD
  simp only [Submodule.map_span,Set.image_pair,hd,first_flat,second_flat]
  rw [←he,BackgroundTime.flatVector_orthogonal,BackgroundTime.flatVector_orthogonal]
  simpa only [timeFrame,liftCovector_spec] using hs

/-- Around an arbitrary flat normalized frame, the realizing intrinsic slice
may be restricted to any prescribed neighborhood in axes, phase and normal coordinates. -/
theorem local_small_slices_hemisphere {t : ℝ} (ht : 0<t) {f₀ : Frame} (hf₀ : f₀∈zeroSet) :
    ∃ (S : Axes) (c₀ s₀ : ℝ), 0≤S.b ⬝ᵥ north ∧ c₀^2+s₀^2=1 ∧
      ∀ W ∈ 𝓝 ((![1,0,0],north,c₀,s₀,0) : Vec × Vec × ℝ × ℝ × Normal),
        ∀ᶠ f in 𝓝 f₀, ∃ (F : Axes) (c s : ℝ) (h : c^2+s^2=1) (z : Normal),
          (F.p,F.b,c,s,z) ∈ W ∧ |z 0|<1 ∧ IsSlice ht f (F.rotation.trans S.rotation) h z := by
  obtain ⟨S,c,s,H,hn,h,hH,h₀,he⟩ := recenter_hemisphere hf₀
  refine ⟨S,c,s,hn,h,?_⟩
  intro W hW
  have hnear : Tendsto H (𝓝 f₀) (𝓝 (frameChange S.rotation (centerFrame c s))) := h₀ ▸ hH.tendsto f₀
  filter_upwards [hnear.eventually (controlled_orbit_slice S.rotation h hW)] with f hv
  obtain ⟨hp,hx,hy,hB⟩ := he f
  obtain ⟨F,C,T,z,hcs,hd,hw,hP,hS⟩ := hv (hp ▸ f.2.1) (hp ▸ f.2.2.1) hx hy
  exact ⟨F,C,T,hcs,z,hw,hd,isSlice_of_ambient ht f _ hcs z (hP.trans hp) (hS.trans hB)⟩

theorem local_small_slices_oriented {t : ℝ} (ht : 0<t) {f₀ : Frame} (hf₀ : f₀∈zeroSet) :
    ∃ (S : Axes) (c₀ s₀ : ℝ), c₀^2+s₀^2=1 ∧
      ∀ W ∈ 𝓝 ((![1,0,0],north,c₀,s₀,0) : Vec × Vec × ℝ × ℝ × Normal),
        ∀ᶠ f in 𝓝 f₀, ∃ (F : Axes) (c s : ℝ) (h : c^2+s^2=1) (z : Normal),
          (F.p,F.b,c,s,z) ∈ W ∧ |z 0|<1 ∧ IsSlice ht f (F.rotation.trans S.rotation) h z := by
  obtain ⟨F,c,s,_,h,he⟩:=local_small_slices_hemisphere ht hf₀
  exact ⟨F,c,s,h,he⟩

theorem local_small_slices {t : ℝ} (ht : 0<t) {f₀ : Frame} (hf₀ : f₀∈zeroSet) :
    ∃ (S : Orthogonal) (c₀ s₀ : ℝ), c₀^2+s₀^2=1 ∧
      ∀ W ∈ 𝓝 ((![1,0,0],north,c₀,s₀,0) : Vec × Vec × ℝ × ℝ × Normal),
        ∀ᶠ f in 𝓝 f₀, ∃ (F : Axes) (c s : ℝ) (h : c^2+s^2=1) (z : Normal),
          (F.p,F.b,c,s,z) ∈ W ∧ |z 0|<1 ∧ IsSlice ht f (F.rotation.trans S) h z := by
  obtain ⟨F,c,s,h,he⟩:=local_small_slices_oriented ht hf₀
  exact ⟨F.rotation,c,s,h,he⟩

/-- For every positive normal radius, a single open neighborhood of the
entire flat locus is covered by genuine slices of that radius. -/
theorem small_slices_cover {t : ℝ} (ht : 0<t) {r : ℝ} (hr : 0<r) :
    ∃ U : Set Frame, IsOpen U ∧ zeroSet ⊆ U ∧ ∀ f ∈ U,
      ∃ (R : Orthogonal) (c s : ℝ) (h : c^2+s^2=1) (z : Normal), ‖z‖<r ∧ IsSlice ht f R h z := by
  let T : Set Frame := {f | ∃ (R : Orthogonal) (c s : ℝ) (h : c^2+s^2=1) (z : Normal),
    ‖z‖<r ∧ IsSlice ht f R h z}
  refine ⟨interior T,isOpen_interior,?_,fun f hf => (show f∈T from interior_subset hf)⟩
  intro f₀ hf₀
  obtain ⟨S,c,s,h,he⟩ := local_small_slices ht hf₀
  let W : Set (Vec × Vec × ℝ × ℝ × Normal) := {p | ‖p.2.2.2.2‖<r}
  have hw : W ∈ 𝓝 (![1,0,0],north,c,s,0) :=
    (isOpen_lt continuous_snd.snd.snd.snd.norm continuous_const).mem_nhds (by simpa using hr)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [he W hw] with f hv
  obtain ⟨F,C,T,hC,z,hz,_,hS⟩ := hv
  exact ⟨_,_,_,hC,z,hz,hS⟩

/-- Actual curvature on the two vectors of the rotated latitude slice. -/
def sliceNumerator {t : ℝ} (ht : 0<t) (g : TotalMetric) (R : Orthogonal) {c s : ℝ} (h : c^2+s^2=1)
    (z : Normal) : ℝ :=
  curvatureNumerator g (totalMap R (sphereBase h z))
    (tangentChange R (sphereBase h z) (timeFrame ht h z).1) (tangentChange R (sphereBase h z) (timeFrame ht h z).2)

theorem numerator_pos_of_slice {t : ℝ} (ht : 0<t) (g : TotalMetric) {f : Frame} {R : Orthogonal}
    {c s : ℝ} {h : c^2+s^2=1} {z : Normal} (hs : IsSlice ht f R h z)
    (hp : 0<sliceNumerator ht g R h z) : 0<numerator ht g f := by
  let U := tangentChange R (sphereBase h z) (timeFrame ht h z).1
  let V := tangentChange R (sphereBase h z) (timeFrame ht h z).2
  have hU : U ∈ span ℝ {first ht f,second ht f} := hs.2 ▸ subset_span (by simp [U])
  have hV : V ∈ span ℝ {first ht f,second ht f} := hs.2 ▸ subset_span (by simp [V])
  obtain ⟨a,b,hab⟩ := mem_span_pair.mp hU
  obtain ⟨c,d,hcd⟩ := mem_span_pair.mp hV
  change 0<curvatureNumerator g _ U V at hp
  rw [hs.1,←hab,←hcd,curvatureNumerator_frame_change] at hp
  by_contra! hn
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn)

/-- Local strict positivity in the moving latitude slices supplies the compact
flat-germ condition used to globalize positivity for the perturbed metric. -/
theorem flat_germs_of_slice_germs_hemisphere {t : ℝ} (ht : 0<t) (g : ℝ → TotalMetric)
    (hs : ∀ (S : Axes),0≤S.b ⬝ᵥ north → ∀ (c₀ s₀ : ℝ), c₀^2+s₀^2=1 →
      ∃ W ∈ 𝓝 ((![1,0,0],north,c₀,s₀,0) : Vec × Vec × ℝ × ℝ × Normal),
        ∀ᶠ q in 𝓝 (0:ℝ), 0<q → ∀ (F : Axes) (c s : ℝ) (h : c^2+s^2=1) (z : Normal),
          (F.p,F.b,c,s,z)∈W → 0<sliceNumerator ht (g q) (F.rotation.trans S.rotation) h z) :
    ∀ f₀ ∈ zeroSet, ∀ᶠ v in 𝓝 ((0:ℝ),f₀), 0<v.1 → 0<numerator ht (g v.1) v.2 := by
  intro f₀ hf₀
  obtain ⟨S,c,s,hn,h,he⟩ := local_small_slices_hemisphere ht hf₀
  obtain ⟨W,hW,hq⟩ := hs S hn c s h
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually hq,
    continuous_snd.continuousAt.tendsto.eventually (he W hW)] with v hv hf hpos
  obtain ⟨F,C,T,hC,z,hz,_,hS⟩ := hf
  exact numerator_pos_of_slice ht _ hS (hv hpos F C T hC z hz)

theorem flat_germs_of_slice_germs_oriented {t : ℝ} (ht : 0<t) (g : ℝ → TotalMetric)
    (hs : ∀ (S : Axes) (c₀ s₀ : ℝ), c₀^2+s₀^2=1 →
      ∃ W ∈ 𝓝 ((![1,0,0],north,c₀,s₀,0) : Vec × Vec × ℝ × ℝ × Normal),
        ∀ᶠ q in 𝓝 (0:ℝ), 0<q → ∀ (F : Axes) (c s : ℝ) (h : c^2+s^2=1) (z : Normal),
          (F.p,F.b,c,s,z)∈W → 0<sliceNumerator ht (g q) (F.rotation.trans S.rotation) h z) :
    ∀ f₀ ∈ zeroSet, ∀ᶠ v in 𝓝 ((0:ℝ),f₀), 0<v.1 → 0<numerator ht (g v.1) v.2 := by
  exact flat_germs_of_slice_germs_hemisphere ht g (fun F _=>hs F)

theorem flat_germs_of_slice_germs {t : ℝ} (ht : 0<t) (g : ℝ → TotalMetric)
    (hs : ∀ (S : Orthogonal) (c₀ s₀ : ℝ), c₀^2+s₀^2=1 →
      ∃ W ∈ 𝓝 ((![1,0,0],north,c₀,s₀,0) : Vec × Vec × ℝ × ℝ × Normal),
        ∀ᶠ q in 𝓝 (0:ℝ), 0<q → ∀ (F : Axes) (c s : ℝ) (h : c^2+s^2=1) (z : Normal),
          (F.p,F.b,c,s,z)∈W → 0<sliceNumerator ht (g q) (F.rotation.trans S) h z) :
    ∀ f₀ ∈ zeroSet, ∀ᶠ v in 𝓝 ((0:ℝ),f₀), 0<v.1 → 0<numerator ht (g v.1) v.2 := by
  exact flat_germs_of_slice_germs_oriented ht g (fun F=>hs F.rotation)

end Petersen.CompactPlanes
