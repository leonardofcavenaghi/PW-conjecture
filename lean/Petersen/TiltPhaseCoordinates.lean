import Petersen.TiltInverse
import Petersen.QuadraticFlagBound

/-! # Local inverse for both tilted physical longitudes and both flat-axis tilts -/

noncomputable section
open Filter Topology Matrix
open scoped Matrix ContDiff
namespace Petersen.MixedHalfTurn
open Real hiding Angle
open Background Perturbation AngularVariation AngularChart Background.LatitudeSlice CompactPlanes HorizontalAxis
local notation "Frame" => Background.LatitudeSlice.Axes

/-- Components of an equatorial point in its moving zeroth-longitude basis. -/
def phasesXY (q : Angle) (p : Vec) : Angle := (p ⬝ᵥ east q,p ⬝ᵥ (axis q ⨯₃ east q))

theorem phases_recover (q : Angle) (p : Vec) (hp : lengthSq p=1) (hpb : p ⬝ᵥ axis q=0) :
    (phasesXY q p).1^2+(phasesXY q p).2^2=1 ∧
    (phasesXY q p).1 • east q+(phasesXY q p).2 • (axis q ⨯₃ east q)=p := by
  let F := tiltedAxes q 0
  have he : F.p=east q := by simp [F,tiltedAxes,points,circle]
  have hb : F.b=axis q := rfl
  obtain ⟨w,rfl⟩ := F.linear_bijective.2 p
  have u₀ : F.linear w ⬝ᵥ F.p=w 0 := by rw [←F.linear_p,F.preserves_dot]; simp [dotProduct,Fin.sum_univ_three]
  have u₁ : F.linear w ⬝ᵥ F.a=w 1 := by rw [←F.linear_a,F.preserves_dot]; simp [dotProduct,Fin.sum_univ_three]
  have u₂ : F.linear w ⬝ᵥ F.b=w 2 := by rw [←F.linear_b,F.preserves_dot]; simp [dotProduct,Fin.sum_univ_three]
  have hw : w 2=0 := u₂.symm.trans hpb
  have hxy : phasesXY q (F.linear w)=(w 0,w 1) := Prod.ext (by simpa only [phasesXY,←he] using u₀) (by simpa only [phasesXY,Axes.a,he,hb] using u₁)
  rw [hxy]
  constructor
  · change F.linear w ⬝ᵥ F.linear w=1 at hp
    rw [F.preserves_dot,Matrix.vec3_dotProduct,hw] at hp
    change _+_=1
    nlinarith only [hp]
  · change _=w 0 • F.p+w 1 • F.a+w 2 • F.b
    simp [hw,he,hb,Axes.a]

/-- Cartesian parameters of tilted flags about an arbitrary physical pair
of longitudes θ and θ+δ. They extend continuously off the valid-flag set
at the center. -/
def liftParameters (θ δ : ℝ) (k : SliceFlags) : Angle × Angle :=
  let S := longitudeAxes θ
  let q := tiltInverse (S.linear k.2.1)
  let xy := phasesXY q (S.linear k.1)
  let a := phaseInverse θ xy.1 xy.2
  let d := phaseInverse δ k.2.2.1 k.2.2.2
  (q,a,a+d)

private theorem phasesXY_cont : Continuous (fun z : Angle × Vec => phasesXY z.1 z.2) := by
  have hE := east_smooth.comp (contDiff_fst (E:=Angle) (F:=Vec))
  have hB := axis_smooth.comp (contDiff_fst (E:=Angle) (F:=Vec))
  have hC : ContDiff ℝ ∞ (fun z : Angle × Vec => axis z.1 ⨯₃ east z.1) :=
    ((crossProduct : Vec →ₗ[ℝ] Vec →ₗ[ℝ] Vec).toContinuousBilinearMap.contDiff.comp hB).clm_apply hE
  have hp (i : Fin 3) : Continuous (fun z : Angle × Vec => z.2 i) := (continuous_apply i).comp continuous_snd
  exact (continuous_finsetSum _ (fun i _ => (hp i).mul ((continuous_apply i).comp hE.continuous))).prodMk
    (continuous_finsetSum _ (fun i _ => (hp i).mul ((continuous_apply i).comp hC.continuous)))

private theorem phaseInverse_cont (θ : ℝ) : Continuous (fun x : Angle => phaseInverse θ x.1 x.2) := by
  unfold phaseInverse; fun_prop

private theorem physical_center (θ : ℝ) :
    (longitudeAxes θ).linear ![1,0,0]=![cos θ,sin θ,0] ∧ (longitudeAxes θ).linear north=ez :=
  ⟨(longitudeAxes θ).linear_p,(longitudeAxes θ).linear_b⟩

private theorem xy_center (θ : ℝ) : phasesXY 0 ![cos θ,sin θ,0]=(cos θ,sin θ) := by
  simp [phasesXY,ex,ez,crossProduct,dotProduct,Fin.sum_univ_three]

theorem liftParameters_center (θ δ : ℝ) :
    liftParameters θ δ (centralFlag (cos δ) (sin δ))=(0,θ,θ+δ) := by
  simp only [liftParameters,centralFlag,(physical_center θ).1,(physical_center θ).2,
    tiltInverse_north,xy_center,phaseInverse_center]

theorem liftParameters_cont (θ δ : ℝ) :
    ContinuousAt (liftParameters θ δ) (centralFlag (cos δ) (sin δ)) := by
  let S := (longitudeAxes θ).linear.toContinuousLinearMap
  let z := centralFlag (cos δ) (sin δ)
  have hb : ContinuousAt (fun k : SliceFlags => S k.2.1) z := (S.continuous.comp continuous_snd.fst).continuousAt
  have hq : ContinuousAt (fun k : SliceFlags => tiltInverse (S k.2.1)) z := by
    have ht : ContinuousAt tiltInverse (S z.2.1) := by
      show ContinuousAt tiltInverse ((longitudeAxes θ).linear north)
      rw [(physical_center θ).2]
      exact tiltInverse_cont
    exact ht.comp (f:=fun k : SliceFlags => S k.2.1) hb
  have hxy := phasesXY_cont.continuousAt.comp (hq.prodMk ((S.continuous.comp continuous_fst).continuousAt))
  have ha := (phaseInverse_cont θ).continuousAt.comp hxy
  have hd := (phaseInverse_cont δ).continuousAt.comp (continuous_snd.snd.continuousAt (x:=z))
  exact hq.prodMk (ha.prodMk (ha.add hd))

/-- The lifted coordinates recover the physical frame and the exact phase
data of every nearby valid flag, even when sin δ is zero. -/
theorem liftParameters_realizes (θ δ : ℝ) :
    ∀ᶠ k in 𝓝 (centralFlag (cos δ) (sin δ)), ∀ G : Frame, G.p=k.1 → G.b=k.2.1 →
      k.2.2.1^2+k.2.2.2^2=1 →
      let z := liftParameters θ δ k
      tiltedAxes z.1 z.2=composeAxes (longitudeAxes θ) G ∧
        cos (z.2.2-z.2.1)=k.2.2.1 ∧ sin (z.2.2-z.2.1)=k.2.2.2 := by
  let S := longitudeAxes θ
  let z₀ := centralFlag (cos δ) (sin δ)
  let B := fun k : SliceFlags => S.linear k.2.1
  let P := fun k : SliceFlags => S.linear k.1
  let q := fun k => tiltInverse (B k)
  let xy := fun k => phasesXY (q k) (P k)
  have hB : Continuous B := S.linear.toContinuousLinearMap.continuous.comp continuous_snd.fst
  have hP : Continuous P := S.linear.toContinuousLinearMap.continuous.comp continuous_fst
  have hB₀ : B z₀=ez := (physical_center θ).2
  have hxy : ContinuousAt xy z₀ := phasesXY_cont.continuousAt.comp ((liftParameters_cont θ δ).fst.prodMk hP.continuousAt)
  have hxy₀ : xy z₀=(cos θ,sin θ) := by simp only [xy,q,hB₀,tiltInverse_north,show P z₀=_ from (physical_center θ).1,xy_center]
  have hn : ∀ᶠ k in 𝓝 z₀,0<B k 2 := by
    apply ((continuous_apply (2:Fin 3)).comp hB).continuousAt.eventually (p:=fun a : ℝ => 0<a)
    rw [Function.comp_apply,hB₀]
    exact lt_mem_nhds (show (0:ℝ)<1 by norm_num)
  have h₁ : ∀ᶠ k in 𝓝 z₀,0<cos θ*(xy k).1+sin θ*(xy k).2 := by
    have ha : ContinuousAt (fun k => cos θ*(xy k).1+sin θ*(xy k).2) z₀ := (continuousAt_const.mul hxy.fst).add (continuousAt_const.mul hxy.snd)
    apply continuousAt_const.eventually_lt ha
    rw [hxy₀]
    nlinarith [cos_sq_add_sin_sq θ]
  have h₂ : ∀ᶠ k in 𝓝 z₀,0<cos δ*k.2.2.1+sin δ*k.2.2.2 := by
    apply continuousAt_const.eventually_lt ((continuousAt_const.mul continuous_snd.snd.fst.continuousAt).add
      (continuousAt_const.mul continuous_snd.snd.snd.continuousAt))
    change 0<cos δ*cos δ+sin δ*sin δ
    nlinarith [cos_sq_add_sin_sq δ]
  filter_upwards [hn,h₁,h₂] with k hn h₁ h₂ G hp hb hphase
  let F := composeAxes S G
  have hpb : P k ⬝ᵥ B k=0 := by change S.linear k.1 ⬝ᵥ S.linear k.2.1=0; rw [←hp,←hb,S.preserves_dot,G.perp]
  have hunitB : lengthSq (B k)=1 := by change S.linear k.2.1 ⬝ᵥ S.linear k.2.1=1; rw [←hb,S.preserves_dot]; exact G.b_unit
  have hunitP : lengthSq (P k)=1 := by change S.linear k.1 ⬝ᵥ S.linear k.1=1; rw [←hp,S.preserves_dot]; exact G.p_unit
  have haxis : axis (q k)=B k := tiltInverse_axis hunitB hn
  obtain ⟨hxyunit,hpt⟩ := phases_recover (q k) (P k) hunitP (haxis.symm ▸ hpb)
  let a := phaseInverse θ (xy k).1 (xy k).2
  let d := phaseInverse δ k.2.2.1 k.2.2.2
  obtain ⟨ha,hb'⟩ := phaseInverse_pair θ hxyunit h₁
  obtain ⟨hc,hs⟩ := phaseInverse_pair δ hphase h₂
  change tiltedAxes (q k) (a,a+d)=F ∧ cos (a+d-a)=_ ∧ sin (a+d-a)=_
  rw [add_sub_cancel_left]
  refine ⟨?_,hc,hs⟩
  have heP : (tiltedAxes (q k) (a,a+d)).p=F.p := by
    change cos a • east (q k)+sin a • (axis (q k) ⨯₃ east (q k))=S.linear G.p
    rw [show cos a=(xy k).1 from ha,show sin a=(xy k).2 from hb',hp]
    exact hpt
  have heB : (tiltedAxes (q k) (a,a+d)).b=F.b := by
    change axis (q k)=S.linear G.b
    rw [hb]; exact haxis
  exact (show ∀ U V : Frame, U.p=V.p → U.b=V.b → U=V by
    intro U V h₁ h₂; cases U; cases V; simp_all) _ _ heP heB

end Petersen.MixedHalfTurn
