import Petersen.LatitudeSectionalMinimum
import Petersen.LatitudeSliceCoordinates

/-! # The fixed-base four-plane chart in moving latitude coordinates -/

noncomputable section
open Filter Topology Matrix Submodule
open scoped Matrix ContDiff
namespace Petersen.FixedLatitude
open Background BackgroundCurvature Background.LatitudeSlice CompactPlanes

def X {a b : ℝ} (h : a^2+b^2=1) (v : Normal) : E₄ :=
  chartChange h (vector ![1,v 0,0,v 1])

def Y {a b : ℝ} (h : a^2+b^2=1) (v : Normal) : E₄ :=
  chartChange h (vector ![0,v 2,1,v 3])

/-- The plane graph has a unit minor in its two angular coordinates. -/
def plane (S : Orthogonal) {a b : ℝ} (h : a^2+b^2=1) (v : Normal) : PlaneFrame :=
  let J := tangentChange S (center h)
  ⟨totalMap S (center h),J (X h v),J (Y h v),by
    let L := (chartChange h).trans J
    have hx : L (vector ![1,v 0,0,v 1])=J (X h v) := rfl
    have hy : L (vector ![0,v 2,1,v 3])=J (Y h v) := rfl
    apply linearIndependent_fin2.mpr
    constructor
    · intro he
      change J (Y h v)=0 at he
      rw [←hy,show (0:E₄)=L 0 from L.map_zero.symm] at he
      have hh := congrArg (fun q : E₄ => q.2 0) (L.injective he)
      norm_num [vector_eq,Matrix.cons_val_two] at hh
    · intro c he
      change c • J (Y h v)=J (X h v) at he
      rw [←hy,←hx,←map_smul] at he
      have hh := congrArg (fun q : E₄ => q.1 0) (L.injective he)
      norm_num [vector_eq,Matrix.cons_val_two] at hh⟩

private def raw {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (v : Normal) : FrameData :=
  let p := center h
  (Cheeger.ambientPoint p,BackgroundTime.flatVector ht p ((1+t) • X h v+t • Y h v),
    BackgroundTime.flatVector ht p (t • X h v+(1+t) • Y h v))

private theorem raw_origin {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) :
    raw ht h 0=centerFrame a b := by
  let p := center h
  have hp : Cheeger.ambientPoint p=Certificate.CheegerCurvature.center a b := rfl
  let A : E₄ →L[ℝ] Background.Total := Cheeger.ambientD p
  have hx : A (X h 0)=Certificate.CheegerCurvature.embed a b ![1,0,0,0] := ambientD_center h _
  have hy : A (Y h 0)=Certificate.CheegerCurvature.embed a b ![0,0,1,0] := ambientD_center h _
  have hU : BackgroundTime.flatVector ht p ((1+t) • X h 0+t • Y h 0) = first a b 1 0 0 := by
    apply (LinearEquiv.symm_apply_eq _).mpr
    change A (_ • X h 0 + _ • Y h 0) = _
    rw [map_add,map_smul,map_smul,hx,hy,cometricEquiv_apply,hp]
    ext i <;> fin_cases i <;>
      simp [cometricHalf,LatitudeSlice.first,Certificate.CheegerCurvature.embed,Certificate.CheegerCurvature.center,
        rotation,momentum,crossProduct] <;> ring
  have hV : BackgroundTime.flatVector ht p (t • X h 0+(1+t) • Y h 0) = second a b 1 0 0 0 := by
    apply (LinearEquiv.symm_apply_eq _).mpr
    change A (_ • X h 0 + _ • Y h 0) = _
    rw [map_add,map_smul,map_smul,hx,hy,cometricEquiv_apply,hp]
    ext i <;> fin_cases i <;>
      simp [cometricHalf,LatitudeSlice.second,Certificate.CheegerCurvature.embed,Certificate.CheegerCurvature.center,
        rotation,momentum,crossProduct] <;> grind only
  exact Prod.ext (by simp [raw,centerFrame,point,hp,p]; rfl) (Prod.ext hU hV)

theorem X_smooth {a b : ℝ} (h : a^2+b^2=1) : ContDiff ℝ ∞ (X h) := by
  unfold X vector
  apply (chartChange h).toContinuousLinearMap.contDiff.comp
  apply ContDiff.sum
  intro i _
  fin_cases i <;> simp <;> fun_prop

theorem Y_smooth {a b : ℝ} (h : a^2+b^2=1) : ContDiff ℝ ∞ (Y h) := by
  unfold Y vector
  apply (chartChange h).toContinuousLinearMap.contDiff.comp
  apply ContDiff.sum
  intro i _
  fin_cases i <;> simp <;> fun_prop

private theorem raw_smooth {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) : ContDiff ℝ ∞ (raw ht h) := by
  let p := center h
  let D := (cometricEquiv (Cheeger.ambientPoint p) ht).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (Cheeger.ambientD p)
  have hX := X_smooth h
  have hY := Y_smooth h
  change ContDiff ℝ ∞ (fun v => (Cheeger.ambientPoint p,D ((1+t) • X h v+t • Y h v),D (t • X h v+(1+t) • Y h v)))
  fun_prop

private theorem rebasis {V : Type*} [AddCommGroup V] [Module ℝ V] {t : ℝ} (ht : 0<t) (X Y : V) :
    span ℝ {(1+t) • X+t • Y,t • X+(1+t) • Y}=span ℝ {X,Y} := by
  let U := (1+t) • X+t • Y
  let V' := t • X+(1+t) • Y
  have H : 1+2*t ≠ 0 := by linarith
  apply le_antisymm
  · apply span_le.mpr
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    exact ⟨mem_span_pair.mpr ⟨1+t,t,rfl⟩,mem_span_pair.mpr ⟨t,1+t,rfl⟩⟩
  · apply span_le.mpr
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
    refine ⟨mem_span_pair.mpr ⟨(1+t)/(1+2*t),-t/(1+2*t),?_⟩,
      mem_span_pair.mpr ⟨-t/(1+2*t),(1+t)/(1+2*t),?_⟩⟩ <;> rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,add_add_add_comm,←add_smul,←add_smul] <;>
    have h1 : (1+t)/(1+2*t)*(1+t)+ -t/(1+2*t)*t=1 := by field_simp [H]; ring
    all_goals have h2 : (1+t)/(1+2*t)*t + -t/(1+2*t)*(1+t)=0 := by ring
    all_goals simp_all [add_comm]

/-- Around every reference phase, the entire fixed-base chart consists
of actual moving-latitude planes, and the representing axis, phase and
four normal components are smooth at the central plane. The equality
of sectional curvatures holds simultaneously for every smooth metric. -/
theorem coordinates {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (S : Orthogonal) :
    ∃ (d : Normal → Vec) (k : Normal → ℝ × ℝ × Normal),
      ContDiff ℝ ∞ d ∧ d 0=north ∧ ContDiff ℝ ∞ k ∧ k 0=(a,b,0) ∧
      ∀ᶠ v in 𝓝 0, ∃ F : Axes, F.p=![1,0,0] ∧ F.b=d v ∧
        ∃ hc : (k v).1^2+(k v).2.1^2=1, |(k v).2.2 0|<1 ∧ ∀ g : TotalMetric,
        sectional g (plane S h v) = sliceSectional ht g (F.rotation.trans S) hc (k v).2.2 := by
  obtain ⟨d,k,hd,hd₀,hk,hk₀,hs⟩ := global_local_slice_coordinates h
  let f := raw ht h
  have h₀ : f 0=centerFrame a b := raw_origin ht h
  have hf : ContDiff ℝ ∞ f := raw_smooth ht h
  refine ⟨d ∘ f,k ∘ f,hd.comp hf,by simp [Function.comp_apply,h₀,hd₀],
    hk.comp hf,by simp [Function.comp_apply,h₀,hk₀],?_⟩
  have hf₀ : Tendsto f (𝓝 0) (𝓝 (centerFrame a b)) := h₀ ▸ hf.continuous.tendsto 0
  filter_upwards [hf₀ hs] with v hv
  let p := center h
  let U := (1+t) • X h v+t • Y h v
  let V := t • X h v+(1+t) • Y h v
  obtain ⟨F,hp,hb,hc,hsmall,hpoint,hspan⟩ := hv (Cheeger.point_unit p.1) (Cheeger.point_unit p.2)
    (BackgroundTime.flatVector_tangent ht p U) (BackgroundTime.flatVector_tangent ht p V)
  refine ⟨F,hp,hb,hc,hsmall,fun g => ?_⟩
  let z := (k (f v)).2.2
  let q := sphereBase hc z
  let R := F.rotation.trans S
  have he : totalMap R q=totalMap S p := ambientPoint_injective (by
    rw [ambient_totalMap,ambient_totalMap,ambient_comp,sphereBase_ambient,hpoint]; rfl)
  apply (sectional_eq_of_span g _ _ he ?_).symm
  let D : E₄ →ₗ[ℝ] Background.Total := (cometricEquiv (Cheeger.ambientPoint (totalMap S p)) ht).symm.toLinearMap.comp (Cheeger.ambientD (totalMap S p)).toLinearMap
  have hi : Function.Injective D := (cometricEquiv _ ht).symm.injective.comp (Cheeger.ambientD_injective _)
  apply Submodule.map_injective_of_injective hi
  have hD (y : E₄) : D y=BackgroundTime.flatVector ht (totalMap S p) y := rfl
  simp only [rotatedPlane,plane,Submodule.map_span,Set.image_pair,hD]
  change span ℝ {BackgroundTime.flatVector ht (totalMap S p) (tangentChange R q _),
    BackgroundTime.flatVector ht (totalMap S p) (tangentChange R q _)} = _
  have hr (y : E₄) :  BackgroundTime.flatVector ht (totalMap S p) (tangentChange R q y) =
      ambientTotal R (BackgroundTime.flatVector ht q y) := he ▸ BackgroundTime.flatVector_orthogonal ht R q y
  rw [hr,hr]
  simp only [Function.comp_apply,R,q,z,p,timeFrame,liftCovector_spec,ambient_comp,BackgroundTime.flatVector_orthogonal]
  have hsp := congrArg (Submodule.map (ambientTotal S).toLinearMap) hspan
  simp only [Submodule.map_span,Set.image_pair] at hsp
  apply hsp.trans
  let L : E₄ →ₗ[ℝ] Background.Total := (cometricEquiv (Cheeger.ambientPoint p) ht).symm.toLinearMap.comp (Cheeger.ambientD p).toLinearMap
  have hL := congrArg (Submodule.map ((ambientTotal S).toLinearMap.comp L)) (rebasis ht (X h v) (Y h v))
  simpa only [Submodule.map_span,Set.image_pair] using hL

end Petersen.FixedLatitude
