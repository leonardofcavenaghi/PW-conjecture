import Petersen.LatitudeCoverage

/-! # Identification of actual nearby tangent planes with the intrinsic slices -/

noncomputable section
namespace Petersen.Background.LatitudeSlice
open BackgroundCurvature Matrix Submodule Filter Topology
open scoped Matrix

private def pairChange (R : Orthogonal) : Total ≃L[ℝ] Total := (ambientMap R).prodCongr (ambientMap R)

def frameChange (R : Orthogonal) : FrameData ≃L[ℝ] FrameData :=
  (pairChange R).prodCongr ((pairChange R).prodCongr (pairChange R))

theorem ambient_comp (R S : Orthogonal) (u : Total) :
    ambientTotal (R.trans S) u = ambientTotal S (ambientTotal R u) := by
  have h (x : Vec) : ambientMap (R.trans S) x = ambientMap S (ambientMap R x) := by
    change Cheeger.coords (S (R (Cheeger.coords.symm x))) =
      Cheeger.coords (S (Cheeger.coords.symm (Cheeger.coords (R (Cheeger.coords.symm x)))))
    rw [Cheeger.coords.symm_apply_apply]
  exact Prod.ext (h u.1) (h u.2)

/-- A neighborhood of any rotated standard flat frame is covered by the
latitude slices. The coordinates are stated on the actual ambient base and
the plane, and allow changes of the two spanning vectors. -/
theorem nearby_orbit_slice (S : Orthogonal) {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1) :
    ∀ᶠ f in 𝓝 (frameChange S (centerFrame c₀ s₀)), lengthSq f.1.1=1 → lengthSq f.1.2=1 →
      tangent f.1 f.2.1 → tangent f.1 f.2.2 →
      ∃ (R : Orthogonal) (c s : ℝ) (z : Normal), c^2+s^2=1 ∧ |z 0|<1 ∧
        let k := horizontal (z 0)
        let l := height (z 0)
        ambientTotal R (point c s k l)=f.1 ∧
          span ℝ {ambientTotal R (first c s k l (z 2)),ambientTotal R (second c s k l (z 1) (z 3))} =
            span ℝ {f.2.1,f.2.2} := by
  let C := frameChange S
  have hnear : Tendsto C.symm (𝓝 (C (centerFrame c₀ s₀))) (𝓝 (centerFrame c₀ s₀)) := by
    simpa using C.symm.continuous.tendsto (C (centerFrame c₀ s₀))
  filter_upwards [hnear (nearby_rotated_slice h₀)] with f hf
  obtain ⟨f,rfl⟩ := C.surjective f
  simp only [Set.mem_preimage,Set.mem_setOf_eq,C.symm_apply_apply] at hf
  intro hp hq hx hy
  have hlen (v : Vec) : lengthSq (ambientMap S v) = lengthSq v := ambientMap_dot S v v
  have htan (p x : Total) : tangent (ambientTotal S p) (ambientTotal S x) ↔ tangent p x :=
    and_congr ((ambientMap_dot S p.1 x.1).congr_left) ((ambientMap_dot S p.2 x.2).congr_left)
  change lengthSq (ambientMap S f.1.1)=1 at hp
  change lengthSq (ambientMap S f.1.2)=1 at hq
  rw [hlen] at hp hq
  obtain ⟨F,c,s,z,hcs,hd,hP,hB⟩ := hf hp hq ((htan _ _).mp hx) ((htan _ _).mp hy)
  refine ⟨F.rotation.trans S,c,s,z,hcs,hd,?_,?_⟩
  · rw [ambient_comp,hP]; rfl
  · rw [ambient_comp,ambient_comp]
    have he := congrArg (Submodule.map (ambientTotal S).toLinearMap) hB
    simpa only [Submodule.map_span,Set.image_pair] using he

theorem ambientPoint_injective : Function.Injective Cheeger.ambientPoint := by
  intro p q h
  exact Prod.ext (Subtype.ext (Cheeger.coords.injective (congrArg Prod.fst h)))
    (Subtype.ext (Cheeger.coords.injective (congrArg Prod.snd h)))

/-- On a genuine neighborhood of each rotated flat frame, the plane of every
actual Cheeger tangent pair is the image of one of the intrinsic latitude
frames. Its base and tangent plane agree exactly. -/
theorem intrinsic_nearby_slice {t : ℝ} (ht : 0<t) (S : Orthogonal) {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1) :
    ∃ U ∈ 𝓝 (frameChange S (centerFrame c₀ s₀)), ∀ (p : Petersen.Total) (X Y : E₄),
      (Cheeger.ambientPoint p,BackgroundTime.flatVector ht p X,BackgroundTime.flatVector ht p Y) ∈ U →
      ∃ (R : Orthogonal) (c s : ℝ) (h : c^2+s^2=1) (z : Normal), |z 0|<1 ∧
        totalMap R (sphereBase h z)=p ∧
        span ℝ {tangentChange R (sphereBase h z) (timeFrame ht h z).1,
                tangentChange R (sphereBase h z) (timeFrame ht h z).2} = span ℝ {X,Y} := by
  obtain ⟨U,hU,hs⟩ := Filter.eventually_iff_exists_mem.mp (nearby_orbit_slice S h₀)
  refine ⟨U,hU,?_⟩
  intro p X Y hframe
  obtain ⟨R,c,s,z,h,hd,hp,hS⟩ := hs _ hframe (Cheeger.point_unit p.1) (Cheeger.point_unit p.2)
    (BackgroundTime.flatVector_tangent ht p X) (BackgroundTime.flatVector_tangent ht p Y)
  have he : totalMap R (sphereBase h z) = p := ambientPoint_injective (by
    rw [ambient_totalMap,sphereBase_ambient]; exact hp)
  refine ⟨R,c,s,h,z,hd,he,?_⟩
  subst p
  let p := sphereBase h z
  let F : E₄ →ₗ[ℝ] Total := (Background.cometricEquiv (Cheeger.ambientPoint (totalMap R p)) ht).symm.toLinearMap.comp
    (Cheeger.ambientD (totalMap R p)).toLinearMap
  have hi : Function.Injective F := (Background.cometricEquiv _ ht).symm.injective.comp (Cheeger.ambientD_injective _)
  apply Submodule.map_injective_of_injective hi
  simp only [Submodule.map_span,Set.image_pair]
  change span ℝ {BackgroundTime.flatVector ht (totalMap R p) (tangentChange R p _),
    BackgroundTime.flatVector ht (totalMap R p) (tangentChange R p _)} = _
  simp only [BackgroundTime.flatVector_orthogonal,p,timeFrame,liftCovector_spec]
  exact hS

private theorem angular_span (p : Total) (b : Vec) :
    span ℝ {angular p b 1 0,angular p b 0 1}=angularPlane p b := by
  ext w
  rw [mem_span_pair,mem_angularPlane]
  apply exists_congr
  intro u
  apply exists_congr
  intro v
  simp [angular]

/-- Every genuine flat plane admits a spanning pair represented by one of
the rotated central latitude frames, including at each diagonal. -/
theorem flat_frame_representative_hemisphere {t : ℝ} (ht : 0<t) (p : Petersen.Total) (X Y : E₄)
    (hi : LinearIndependent ℝ ![X,Y]) (hK : curvatureNumerator (Cheeger.totalMetric ht) p X Y=0) :
    ∃ (S : Axes) (c s : ℝ), 0≤S.b ⬝ᵥ north ∧ c^2+s^2=1 ∧ ∃ U V : E₄,
      frameChange S.rotation (centerFrame c s) =
        (Cheeger.ambientPoint p,BackgroundTime.flatVector ht p U,BackgroundTime.flatVector ht p V) ∧
      span ℝ {U,V}=span ℝ {X,Y} := by
  let P := Cheeger.ambientPoint p
  let D : E₄ →ₗ[ℝ] Total := (cometricEquiv P ht).symm.toLinearMap.comp (Cheeger.ambientD p).toLinearMap
  have hD : Function.Injective D := (cometricEquiv P ht).symm.injective.comp (Cheeger.ambientD_injective p)
  have hiD := hi.map' D (LinearMap.ker_eq_bot.mpr hD)
  have hpair : D ∘ ![X,Y] = ![D X,D Y] := by funext i; fin_cases i <;> rfl
  have hi' : LinearIndependent ℝ ![D X,D Y] := hpair ▸ hiD
  obtain ⟨b,hb,hB⟩ := (bracketEnergy_zero_iff_angular P (D X) (D Y) (Cheeger.point_unit p.1)
    (Cheeger.point_unit p.2) (BackgroundTime.flatVector_tangent ht p X) (BackgroundTime.flatVector_tangent ht p Y)
    hi' (by positivity : 0<t^3/4)).mp ((BackgroundTime.intrinsic_bracketEnergy ht p X Y).2.mp hK)
  obtain ⟨b,hb,hB,hnorth⟩ : ∃ b : Vec,Equatorial P b ∧ span ℝ {D X,D Y}=angularPlane P b ∧ 0≤b ⬝ᵥ north := by
    by_cases hn : 0≤b ⬝ᵥ north
    · exact ⟨b,hb,hB,hn⟩
    · refine ⟨-b,⟨by simpa only [neg_dotProduct,dotProduct_neg,neg_neg] using hb.axis_unit,
        hb.first_unit,hb.second_unit,by simp only [dotProduct_neg,hb.first_perp,neg_zero],
        by simp only [dotProduct_neg,hb.second_perp,neg_zero]⟩,?_,?_⟩
      · have hspan (v : Vec) : (ℝ ∙ (-v))=(ℝ ∙ v) := by
          ext w
          simp only [mem_span_singleton]
          constructor <;> rintro ⟨a,rfl⟩ <;> exact ⟨-a,by simp⟩
        simpa only [angularPlane,map_neg,LinearMap.neg_apply,hspan] using hB
      · rw [neg_dotProduct]; exact neg_nonneg.mpr (le_of_not_ge hn)
  let F : Axes := ⟨P.1,b,hb.first_unit,hb.axis_unit,hb.first_perp⟩
  let c := P.2 ⬝ᵥ F.p
  let s := P.2 ⬝ᵥ F.a
  have hq : F.linear ![c,s,0]=P.2 := by
    have H := tangent_coordinates (p:=b) (a:=P.1) (v:=P.2) hb.axis_unit hb.first_unit
      (by rw [dotProduct_comm];exact hb.first_perp) (by rw [dotProduct_comm];exact hb.second_perp)
    change c • F.p + s • F.a + (0:ℝ) • F.b = P.2
    simpa only [zero_smul,add_zero] using H.symm
  have hcs : c^2+s^2=1 := by
    have h := F.preserves_dot ![c,s,0] ![c,s,0]
    rw [hq,hb.second_unit] at h
    simp at h
    nlinarith only [h]
  let U := liftCovector ht p (angular P b 1 0) (angular_tangent ..)
  let V := liftCovector ht p (angular P b 0 1) (angular_tangent ..)
  have hU : D U=angular P b 1 0 := liftCovector_spec .. 
  have hV : D V=angular P b 0 1 := liftCovector_spec ..
  refine ⟨F,c,s,hnorth,hcs,U,V,?_,?_⟩
  · change (ambientTotal F.rotation (point c s 1 0),ambientTotal F.rotation (first c s 1 0 0),
      ambientTotal F.rotation (second c s 1 0 0 0))=(P,D U,D V)
    have hr (x : Total) : ambientTotal F.rotation x=(F.linear x.1,F.linear x.2) :=
      Prod.ext (F.ambient_rotation _) (F.ambient_rotation _)
    have hA : F.linear ![-s,c,0]=b ⨯₃ P.2 := by
      rw [← hq,← (show F.linear ![0,0,1]=b from F.linear_b),← F.preserves_cross]
      congr 1
      ext i; fin_cases i <;> simp [cross_apply]
    simp [hr,hU,hV,point,first,second,angular,hq,hA,F.linear_p,F.linear_a]
    exact ⟨rfl,rfl⟩
  · apply Submodule.map_injective_of_injective hD
    simpa only [Submodule.map_span,Set.image_pair,hU,hV,angular_span] using hB.symm

theorem flat_frame_representative_oriented {t : ℝ} (ht : 0<t) (p : Petersen.Total) (X Y : E₄)
    (hi : LinearIndependent ℝ ![X,Y]) (hK : curvatureNumerator (Cheeger.totalMetric ht) p X Y=0) :
    ∃ (S : Axes) (c s : ℝ), c^2+s^2=1 ∧ ∃ U V : E₄,
      frameChange S.rotation (centerFrame c s) =
        (Cheeger.ambientPoint p,BackgroundTime.flatVector ht p U,BackgroundTime.flatVector ht p V) ∧
      span ℝ {U,V}=span ℝ {X,Y} := by
  obtain ⟨F,c,s,_,h,he⟩:=flat_frame_representative_hemisphere ht p X Y hi hK
  exact ⟨F,c,s,h,he⟩

theorem flat_frame_representative {t : ℝ} (ht : 0<t) (p : Petersen.Total) (X Y : E₄)
    (hi : LinearIndependent ℝ ![X,Y]) (hK : curvatureNumerator (Cheeger.totalMetric ht) p X Y=0) :
    ∃ (S : Orthogonal) (c s : ℝ), c^2+s^2=1 ∧ ∃ U V : E₄,
      frameChange S (centerFrame c s) =
        (Cheeger.ambientPoint p,BackgroundTime.flatVector ht p U,BackgroundTime.flatVector ht p V) ∧
      span ℝ {U,V}=span ℝ {X,Y} := by
  obtain ⟨F,c,s,h,H⟩:=flat_frame_representative_oriented ht p X Y hi hK
  exact ⟨F.rotation,c,s,h,H⟩

end Petersen.Background.LatitudeSlice
