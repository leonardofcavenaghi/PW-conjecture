import Petersen.LatitudePlaneCoverage
import Petersen.CenteredCoordinates

/-! # Continuous coordinates for nearby rotated latitude slices -/

noncomputable section
open Filter Topology Matrix Submodule
open scoped Matrix ContDiff
namespace Petersen.Background.LatitudeSlice

private theorem dot_at {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z : Z} {u v : Z → Vec}
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) : ContDiffAt ℝ ∞ (fun f => u f ⬝ᵥ v f) z :=
  (Cheeger.dotB.contDiff.contDiffAt.comp z hu).clm_apply hv

private theorem cross_at {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z : Z} {u v : Z → Vec}
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) : ContDiffAt ℝ ∞ (fun f => u f ⨯₃ v f) z :=
  ((crossProduct : Vec →ₗ[ℝ] Vec →ₗ[ℝ] Vec).toContinuousBilinearMap.contDiff.contDiffAt.comp z hu).clm_apply hv

attribute [local fun_prop] dot_at cross_at

private theorem slopes_at {b a : FrameData → Vec} {z : FrameData}
    (hb : ContDiffAt ℝ ∞ b z) (ha : ContDiffAt ℝ ∞ a z)
    (hd : longitudinalDet z (b z ⨯₃ z.1.1) (a z) ≠ 0) :
    ContDiffAt ℝ ∞ (fun f => graphSlopes f (b f) (a f)) z := by
  let A := fun f : FrameData => b f ⨯₃ f.1.1
  have hA : ContDiffAt ℝ ∞ A z := by dsimp [A]; fun_prop
  have hD : ContDiffAt ℝ ∞ (fun f => longitudinalDet f (A f) (a f)) z := by
    unfold longitudinalDet
    fun_prop
  have hi := hD.inv hd
  have hX : ContDiffAt ℝ ∞ (fun f => graphFirst f (A f) (a f)) z := by unfold graphFirst; fun_prop
  have hY : ContDiffAt ℝ ∞ (fun f => graphSecond f (A f) (a f)) z := by unfold graphSecond; fun_prop
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact dot_at hY.fst hb
  · exact dot_at hX.snd (cross_at contDiffAt_fst.snd ha)
  · exact dot_at hY.snd (cross_at contDiffAt_fst.snd ha)

private def params (f : FrameData) (b : Vec) : ℝ × ℝ × Normal :=
  let a := unitVec (b ⨯₃ f.1.2)
  let j := graphSlopes f b a
  let q := localLongitude f.1.1 b f.1.2
  (q.1,q.2.1,![q.2.2,j 0,j 1,j 2])

private theorem params_at {c s : ℝ} (h : c^2+s^2=1) {b : FrameData → Vec}
    (hbn : ∀ᶠ f in 𝓝 (centerFrame c s), ContDiffAt ℝ ∞ b f) (hb₀ : b (centerFrame c s)=north) :
    (∀ᶠ w in 𝓝 (centerFrame c s), ContDiffAt ℝ ∞ (fun f => params f (b f)) w) ∧ params (centerFrame c s) north = (c,s,0) := by
  have hb := hbn.self_of_nhds
  let z := centerFrame c s
  let C := fun f : FrameData => f.1.2 ⬝ᵥ f.1.1
  let S := fun f : FrameData => f.1.2 ⬝ᵥ (b f ⨯₃ f.1.1)
  let K := fun f : FrameData => √(C f ^ 2 + S f ^ 2)
  let a := fun f : FrameData => b f ⨯₃ f.1.2
  let A := fun f : FrameData => unitVec (a f)
  have hC : ContDiffAt ℝ ∞ C z := by dsimp [C]; fun_prop
  have hS : ContDiffAt ℝ ∞ S z := by dsimp [S]; fun_prop
  have ha : ContDiffAt ℝ ∞ a z := by dsimp [a]; fun_prop
  have hC₀ : C z = c := by simp [C,z,centerFrame,point]
  have hS₀ : S z = s := by
    dsimp only [S]
    rw [show b z=north from hb₀]
    simp [z,centerFrame,point,north,crossProduct]
  have hK : ContDiffAt ℝ ∞ K z := ((hC.pow 2).add (hS.pow 2)).sqrt (by rw [hC₀,hS₀,h]; norm_num)
  have hK₀ : K z = 1 := by simp [K,hC₀,hS₀,h]
  have ha₀ : a z = ![-s,c,0] := by
    dsimp only [a]
    rw [show b z=north from hb₀]
    ext i; fin_cases i <;> simp [z,centerFrame,point,north,crossProduct]
  have hs : c*c+s*s=1 := by nlinarith only [h]
  have hl : lengthSq (a z)=1 := by rw [ha₀]; simp [lengthSq]; nlinarith only [hs]
  have hA₀ : A z = ![-s,c,0] := by
    change (√(lengthSq (a z)))⁻¹ • a z = _
    rw [hl,Real.sqrt_one,inv_one,one_smul,ha₀]
  have hL : ContDiffAt ℝ ∞ (fun f => lengthSq (a f)) z := dot_at ha ha
  have hA : ContDiffAt ℝ ∞ A z := ((hL.sqrt (by simp [hl])).inv (by simp [hl])).smul ha
  have hd : longitudinalDet z (b z ⨯₃ z.1.1) (A z) = 1 := by
    rw [hA₀,show b z=north from hb₀]
    simp [longitudinalDet,z,centerFrame,first,second,point,north,crossProduct]
    nlinarith only [hs]
  have hk : (1:ℝ)+K z ≠ 0 := by rw [hK₀]; norm_num
  have hdet : ContinuousAt (fun f => longitudinalDet f (b f ⨯₃ f.1.1) (A f)) z := by
    apply ContDiffAt.continuousAt (n:=∞) (𝕜:=ℝ)
    unfold longitudinalDet
    fun_prop
  constructor
  · filter_upwards [hbn,hL.continuousAt.eventually_ne (hl.trans_ne one_ne_zero),
      ((hC.pow 2).add (hS.pow 2)).continuousAt.eventually_ne (show C z^2+S z^2 ≠ 0 by rw [hC₀,hS₀,h]; norm_num),
      hK.continuousAt.eventually_ne (hK₀.trans_ne one_ne_zero),
      (continuousAt_const.add hK.continuousAt).eventually_ne hk,hdet.eventually_ne (hd.trans_ne one_ne_zero)] with w hbw hlw hcsw hkw hkw' hdw
    have hcw : ContDiffAt ℝ ∞ C w := by dsimp [C]; fun_prop
    have hsw : ContDiffAt ℝ ∞ S w := by dsimp [S]; fun_prop
    have haw : ContDiffAt ℝ ∞ a w := by dsimp [a]; fun_prop
    have hKw := ((hcw.pow 2).add (hsw.pow 2)).sqrt hcsw
    have hAw : ContDiffAt ℝ ∞ A w :=
      (((dot_at haw haw).sqrt hlw).inv (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (lengthSq_nonneg _) hlw.symm))).smul haw
    have hJ := slopes_at hbw hAw hdw
    have hQ : ContDiffAt ℝ ∞ (fun f => localLongitude f.1.1 (b f) f.1.2) w :=
      (hcw.div hKw hkw).prodMk ((hsw.div hKw hkw).prodMk
        ((dot_at contDiffAt_fst.snd hbw).div (contDiffAt_const.add hKw) hkw'))
    apply hQ.fst.prodMk
    apply hQ.snd.fst.prodMk
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hQ.snd.snd
    · exact (contDiffAt_pi.mp hJ) 0
    · exact (contDiffAt_pi.mp hJ) 1
    · exact (contDiffAt_pi.mp hJ) 2
  · have hq : localLongitude z.1.1 north z.1.2 = (c,s,0) := by
      simp [localLongitude,z,centerFrame,point,north,crossProduct,h]
    have hv : unitVec (north ⨯₃ z.1.2) = ![-s,c,0] := by simpa only [A,a,hb₀,z] using hA₀
    change params z north = _
    simp only [params,hq,hv,Prod.mk.injEq,true_and]
    ext i
    fin_cases i <;> simp [graphSlopes,graphFirst,graphSecond,longitudinalDet,z,centerFrame,point,first,second,north,
      crossProduct,hs,add_comm (s*s) (c*c)]

/-- At each flat frame the chosen axis, phase and four normal coordinates
vary continuously. The normal coordinate is zero at the central frame. -/
theorem global_local_slice_coordinates {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1) :
    ∃ (b : FrameData → Vec) (g : FrameData → ℝ × ℝ × Normal),
      ContDiff ℝ ∞ b ∧ b (centerFrame c₀ s₀)=north ∧
      ContDiff ℝ ∞ g ∧ g (centerFrame c₀ s₀)=(c₀,s₀,0) ∧
      ∀ᶠ f in 𝓝 (centerFrame c₀ s₀), lengthSq f.1.1=1 → lengthSq f.1.2=1 →
        tangent f.1 f.2.1 → tangent f.1 f.2.2 →
        let (c,s,z) := g f
        ∃ F : Axes, F.p=f.1.1 ∧ F.b=b f ∧ c^2+s^2=1 ∧ |z 0|<1 ∧
          let R := BackgroundCurvature.ambientTotal F.rotation
          let k := horizontal (z 0)
          let l := height (z 0)
          R (point c s k l)=f.1 ∧ span ℝ {R (first c s k l (z 2)),R (second c s k l (z 1) (z 3))} =
            span ℝ {f.2.1,f.2.2} := by
  obtain ⟨b,hb,hb₀,he⟩ := nearby_normal_graph_smooth h₀
  obtain ⟨hg,hg₀⟩ := params_at h₀ hb hb₀
  obtain ⟨B,hB,hBe⟩ := RotationExpansion.smooth_extension b _ hb
  obtain ⟨G,hG,hGe⟩ := RotationExpansion.smooth_extension _ _ hg
  refine ⟨B,G,hB,hBe.self_of_nhds.trans hb₀,hG,hGe.self_of_nhds.trans (by dsimp only; rw [hb₀]; exact hg₀),?_⟩
  filter_upwards [he,hBe,hGe] with f hf hbf hgf hp hq hx hy
  rw [hgf,hbf]
  obtain ⟨hu,hper,hunit,hspan⟩ := hf hp hq hx hy
  let F : Axes := ⟨f.1.1,b f,hp,hu,hper⟩
  obtain ⟨hcs,hd,hpoint,hazi,hn⟩ := F.longitude_latitude_explicit f.1.2 hq hunit
  simp only [show F.p=f.1.1 from rfl,show F.b=b f from rfl] at hazi hn
  let R := BackgroundCurvature.ambientTotal F.rotation
  have hR (x : Total) : R x=(F.linear x.1,F.linear x.2) := Prod.ext (F.ambient_rotation _) (F.ambient_rotation _)
  refine ⟨F,rfl,rfl,hcs,hd,?_,?_⟩
  · rw [show BackgroundCurvature.ambientTotal F.rotation = R from rfl,hR]
    exact Prod.ext F.linear_p hpoint
  · rw [show BackgroundCurvature.ambientTotal F.rotation = R from rfl,hR,hR]
    simp only [params,first,second,map_smul,map_add,F.linear_a,F.linear_b,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three]
    dsimp only [localLongitude] at hazi hn ⊢
    rw [hazi,hn]
    exact hspan.symm

theorem smooth_local_slice_coordinates {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1) :
    ∃ (b : FrameData → Vec) (g : FrameData → ℝ × ℝ × Normal),
      ContDiffAt ℝ ∞ b (centerFrame c₀ s₀) ∧ b (centerFrame c₀ s₀)=north ∧
      ContDiffAt ℝ ∞ g (centerFrame c₀ s₀) ∧ g (centerFrame c₀ s₀)=(c₀,s₀,0) ∧
      ∀ᶠ f in 𝓝 (centerFrame c₀ s₀), lengthSq f.1.1=1 → lengthSq f.1.2=1 →
        tangent f.1 f.2.1 → tangent f.1 f.2.2 →
        let (c,s,z) := g f
        ∃ F : Axes, F.p=f.1.1 ∧ F.b=b f ∧ c^2+s^2=1 ∧ |z 0|<1 ∧
          let R := BackgroundCurvature.ambientTotal F.rotation
          let k := horizontal (z 0)
          let l := height (z 0)
          R (point c s k l)=f.1 ∧ span ℝ {R (first c s k l (z 2)),R (second c s k l (z 1) (z 3))} =
            span ℝ {f.2.1,f.2.2} := by
  obtain ⟨b,g,hb,h₀,hg,hg₀,he⟩ := global_local_slice_coordinates h₀
  exact ⟨b,g,hb.contDiffAt,h₀,hg.contDiffAt,hg₀,he⟩

/-- At each flat frame the chosen axis, phase and four normal coordinates
vary continuously. The normal coordinate is zero at the central frame. -/
theorem local_slice_coordinates {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1) :
    ∃ (b : FrameData → Vec) (g : FrameData → ℝ × ℝ × Normal),
      ContinuousAt b (centerFrame c₀ s₀) ∧ b (centerFrame c₀ s₀)=north ∧
      ContinuousAt g (centerFrame c₀ s₀) ∧ g (centerFrame c₀ s₀)=(c₀,s₀,0) ∧
      ∀ᶠ f in 𝓝 (centerFrame c₀ s₀), lengthSq f.1.1=1 → lengthSq f.1.2=1 →
        tangent f.1 f.2.1 → tangent f.1 f.2.2 →
        let (c,s,z) := g f
        ∃ F : Axes, F.p=f.1.1 ∧ F.b=b f ∧ c^2+s^2=1 ∧ |z 0|<1 ∧
          let R := BackgroundCurvature.ambientTotal F.rotation
          let k := horizontal (z 0)
          let l := height (z 0)
          R (point c s k l)=f.1 ∧ span ℝ {R (first c s k l (z 2)),R (second c s k l (z 1) (z 3))} =
            span ℝ {f.2.1,f.2.2} := by
  obtain ⟨b,g,hb,h₀,hg,hg₀,he⟩ := smooth_local_slice_coordinates h₀
  exact ⟨b,g,hb.continuousAt,h₀,hg.continuousAt,hg₀,he⟩

open BackgroundCurvature

/-- A moving slice can be chosen inside any prescribed neighborhood of its
central axes, phase and zero normal coordinates after applying a fixed rotation. -/
theorem controlled_orbit_slice (S : Orthogonal) {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1)
    {W : Set (Vec × Vec × ℝ × ℝ × Normal)} (hW : W ∈ 𝓝 (![1,0,0],north,c₀,s₀,0)) :
    ∀ᶠ f in 𝓝 (frameChange S (centerFrame c₀ s₀)), lengthSq f.1.1=1 → lengthSq f.1.2=1 →
      tangent f.1 f.2.1 → tangent f.1 f.2.2 →
      ∃ (F : Axes) (c s : ℝ) (z : Normal), c^2+s^2=1 ∧ |z 0|<1 ∧ (F.p,F.b,c,s,z)∈W ∧
        let R := ambientTotal (F.rotation.trans S)
        let k := horizontal (z 0)
        let l := height (z 0)
        R (point c s k l)=f.1 ∧ span ℝ {R (first c s k l (z 2)),R (second c s k l (z 1) (z 3))} =
          span ℝ {f.2.1,f.2.2} := by
  let C := frameChange S
  have hnear : Tendsto C.symm (𝓝 (C (centerFrame c₀ s₀))) (𝓝 (centerFrame c₀ s₀)) := by
    simpa using C.symm.continuous.tendsto (C (centerFrame c₀ s₀))
  obtain ⟨b,g,hb,hb₀,hg,hg₀,he⟩ := local_slice_coordinates h₀
  have hpar : ContinuousAt (fun f : FrameData => (f.1.1,b f,g f)) (centerFrame c₀ s₀) :=
    continuousAt_fst.fst.prodMk (hb.prodMk hg)
  have hvalue : ((centerFrame c₀ s₀).1.1,b (centerFrame c₀ s₀),g (centerFrame c₀ s₀)) =
      (![1,0,0],north,c₀,s₀,0) := by rw [hb₀,hg₀]; rfl
  have hw : ∀ᶠ f in 𝓝 (centerFrame c₀ s₀), (f.1.1,b f,g f) ∈ W := hpar (by change W ∈ 𝓝 ((centerFrame c₀ s₀).1.1,b (centerFrame c₀ s₀),g (centerFrame c₀ s₀)); rw [hvalue]; exact hW)
  filter_upwards [hnear he,hnear hw] with f hf hwf
  obtain ⟨f,rfl⟩ := C.surjective f
  simp only [Set.mem_preimage,Set.mem_setOf_eq,C.symm_apply_apply] at hf
  simp only [Set.mem_preimage,Set.mem_setOf_eq,C.symm_apply_apply] at hwf
  intro hp hq hx hy
  have hlen (v : Vec) : lengthSq (ambientMap S v) = lengthSq v := ambientMap_dot S v v
  have htan (p x : Total) : tangent (ambientTotal S p) (ambientTotal S x) ↔ tangent p x :=
    and_congr ((ambientMap_dot S p.1 x.1).congr_left) ((ambientMap_dot S p.2 x.2).congr_left)
  change lengthSq (ambientMap S f.1.1)=1 at hp
  change lengthSq (ambientMap S f.1.2)=1 at hq
  rw [hlen] at hp hq
  obtain ⟨F,hFp,hFb,hcs,hd,hP,hB⟩ := hf hp hq ((htan _ _).mp hx) ((htan _ _).mp hy)
  refine ⟨F,(g f).1,(g f).2.1,(g f).2.2,hcs,hd,?_,?_,?_⟩
  · simpa only [hFp,hFb] using hwf
  · rw [ambient_comp,hP]; rfl
  · rw [ambient_comp,ambient_comp]
    have he := congrArg (Submodule.map (ambientTotal S).toLinearMap) hB
    simpa only [Submodule.map_span,Set.image_pair] using he

end Petersen.Background.LatitudeSlice
