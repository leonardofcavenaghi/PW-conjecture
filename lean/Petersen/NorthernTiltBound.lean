import Petersen.TiltPhaseCoordinates
import Petersen.UniformTiltTaylor
import Petersen.PhysicalPureCubic

/-! # A uniform Section 6 bound on every positively oriented flat axis -/

noncomputable section
open Filter Topology Matrix Set Metric
open scoped Matrix ContDiff
namespace Petersen.MixedHalfTurn
open Real hiding Angle
open Background Perturbation AngularVariation AngularChart Background.LatitudeSlice CompactPlanes HorizontalAxis
local notation "Frame" => Background.LatitudeSlice.Axes

private theorem bounded_phase {x y : ℝ} (h : x^2+y^2=1) :
    ∃ a : ℝ, |a|≤π ∧ cos a=x ∧ sin a=y := by
  have hc := cos_arccos (show -1≤x by nlinarith [sq_nonneg y]) (show x≤1 by nlinarith [sq_nonneg y])
  have hA := arccos_nonneg x
  have hB := arccos_le_pi x
  have hs := sin_sq_add_cos_sq (arccos x)
  rw [hc] at hs
  have hn := sin_nonneg_of_nonneg_of_le_pi hA hB
  rcases le_or_gt 0 y with hy | hy
  · exact ⟨arccos x,by rwa [abs_of_nonneg hA],hc,by nlinarith⟩
  · refine ⟨-arccos x,by rwa [abs_neg,abs_of_nonneg hA],by simpa only [cos_neg] using hc,?_⟩
    rw [sin_neg]; nlinarith

/-- A single compact product of angle boxes represents the complete northern
hemisphere of flat flags. The second longitude differs from the first by a
bounded argument of the prescribed relative phase. -/
theorem north_tilt_representation (F : Frame) (hb : 0≤F.b 2)
    {c s : ℝ} (h : c^2+s^2=1) :
    ∃ v : Angle, ‖v‖≤2*π ∧ tiltedAxes (tiltInverse F.b) v=F ∧ cos (v.2-v.1)=c ∧ sin (v.2-v.1)=s := by
  let q := tiltInverse F.b
  have hq : axis q=F.b := tiltInverse_axis_nonneg F.b_unit hb
  obtain ⟨hu,hr⟩ := phases_recover q F.p F.p_unit (by rw [hq]; exact F.perp)
  obtain ⟨a,ha,hcos,hsin⟩ := bounded_phase hu
  obtain ⟨d,hd,hc,hs⟩ := bounded_phase h
  refine ⟨(a,a+d),?_,?_,by simpa only [add_sub_cancel_left] using hc,by simpa only [add_sub_cancel_left] using hs⟩
  · change max |a| |a+d| ≤ 2*π
    exact max_le (by linarith [pi_pos]) ((abs_add_le _ _).trans (by linarith))
  · have hP : (tiltedAxes q (a,a+d)).p=F.p := by
      change cos a • east q+sin a • (axis q ⨯₃ east q)=F.p
      rw [hcos,hsin]; exact hr
    exact (show ∀ U V : Frame,U.p=V.p → U.b=V.b → U=V by
      intro U V h₁ h₂; cases U; cases V; simp_all) _ _ hP hq

/-- A smooth profile whose value and first tilt differential vanish on the
equatorial torus is O(ρ) uniformly on the full closed northern hemisphere.
The field J can be any scalar on the valid physical flat flags. -/
theorem north_tilt_bound
    {J : ∀ (_ : Frame) (c s : ℝ), c^2+s^2=1 → ℝ} {H : Angle × Angle → ℝ}
    (hH : ContDiff ℝ ∞ H) (he : ∀ q v : Angle,
      J (tiltedAxes q v) (cos (v.2-v.1)) (sin (v.2-v.1)) (cos_sq_add_sin_sq _) = H (q,v))
    (h₀ : ∀ v : Angle,H (0,v)=0) (hd : ∀ v : Angle,fderiv ℝ (fun q => H (q,v)) 0=0) :
    ∃ C : ℝ, 0≤C ∧ ∀ F : Frame, 0≤F.b 2 → ∀ (c s : ℝ) (h : c^2+s^2=1), |J F c s h|≤C*((F.b 0)^2+(F.b 1)^2) := by
  let u := fun p : Angle × Angle => H (p.2,p.1)
  have hu : ContDiff ℝ ∞ u := hH.comp (contDiff_snd.prodMk contDiff_fst)
  obtain ⟨M,hM,hQ⟩ := uniform_normal_quadratic (V:=Angle) (isCompact_closedBall (0:Angle) (2*π))
    (show 0≤π/2 by positivity) hu (fun v _ => h₀ v)
    (fun v _ => (normalDifferential_eq hu v 0).trans (hd v))
  obtain ⟨L,hL,hl⟩ := tiltInverse_bound_north
  refine ⟨M*L,mul_nonneg hM hL,fun F hb c s hc => ?_⟩
  obtain ⟨v,hv,hF,hc,hs⟩ := north_tilt_representation F hb hc
  subst c; subst s
  let q := tiltInverse F.b
  have hval : J F (cos (v.2-v.1)) (sin (v.2-v.1)) hc=H (q,v) := by simpa only [←(show tiltInverse F.b=q from rfl),hF] using he q v
  rw [hval]
  calc
    |H (q,v)|≤M*‖q‖^2 := hQ v (by simpa using hv) q (tiltInverse_norm_le _)
    _ ≤ M*(L*((F.b 0)^2+(F.b 1)^2)) := mul_le_mul_of_nonneg_left (hl F.b F.b_unit hb) hM
    _ = _ := by ring

/-- A global northern estimate gives the estimate in each of the moving
equatorial flag charts. Longitude rotations preserve squared tilt exactly. -/
theorem equatorialTiltBound_of_north {t : ℝ} (ht : 0<t) (v : MetricFamily.AmplitudeSpace)
    {f : Petersen.Total → CorrectionValues} (hf : MetricFamily.SmoothCorrections f) {C : ℝ}
    (hC : ∀ F : Frame,0≤F.b 2 → ∀ (c s : ℝ) (h : c^2+s^2=1),
      |flagJet ht v hf F.rotation h 2|≤C*((F.b 0)^2+(F.b 1)^2)) : EquatorialTiltBound ht v hf := by
  intro θ δ _
  let S := longitudeAxes θ
  have hn : ∀ᶠ k in 𝓝 (centralFlag (cos δ) (sin δ)),(0:ℝ)<k.2.1 2 :=
    ((continuous_apply (2:Fin 3)).comp continuous_snd.fst).continuousAt (lt_mem_nhds (show (0:ℝ)<1 by norm_num))
  refine ⟨C,?_⟩
  filter_upwards [hn] with k hk F hp hb h
  have hB : (composeAxes S F).b=![cos θ*k.2.1 0-sin θ*k.2.1 1,sin θ*k.2.1 0+cos θ*k.2.1 1,k.2.1 2] := by
    change S.linear F.b=_
    rw [hb,←S.ambient_rotation]
    exact rotate_apply θ _
  have hz : (composeAxes S F).b 2=k.2.1 2 := congrFun hB 2
  have hxy : ((composeAxes S F).b 0)^2+((composeAxes S F).b 1)^2=FixedLatitude.tiltSq k := by
    rw [hB]
    change (cos θ*k.2.1 0-sin θ*k.2.1 1)^2+(sin θ*k.2.1 0+cos θ*k.2.1 1)^2=(k.2.1 0)^2+(k.2.1 1)^2
    linear_combination ((k.2.1 0)^2+(k.2.1 1)^2)*(cos_sq_add_sin_sq θ)
  have hh := hC (composeAxes S F) (hz ▸ hk.le) _ _ h
  rw [composeAxes_rotation,hxy] at hh
  exact hh

/-- A vanishing equatorial profile and vanishing tilt differential supply the
full geometric hypothesis used by the intrinsic pure-cubic mean formula. -/
theorem equatorialTiltBound_of_tilted {t : ℝ} (ht : 0<t) (v : MetricFamily.AmplitudeSpace)
    {f : Petersen.Total → CorrectionValues} (hf : MetricFamily.SmoothCorrections f)
    (hu : ContDiff ℝ ∞ (fun z : Angle × Angle => tiltedQuadratic ht v hf z.1 z.2))
    (hz : ∀ z : Angle,tiltedQuadratic ht v hf 0 z=0)
    (hd : ∀ z : Angle,fderiv ℝ (fun q => tiltedQuadratic ht v hf q z) 0=0) :
    EquatorialTiltBound ht v hf := by
  let A := 2*(1+2*t)
  have hA : 0<A := by dsimp [A]; positivity
  let J := fun (F : Frame) (c s : ℝ) (h : c^2+s^2=1) => 1/(1+2*t)*flagJet ht v hf F.rotation h 2/2
  obtain ⟨C,hC,h⟩ := north_tilt_bound (J:=J) hu (fun _ _ => rfl) hz hd
  apply equatorialTiltBound_of_north ht v hf (C:=A*C)
  intro F hb c s hc
  have hJ : A*J F c s hc=flagJet ht v hf F.rotation hc 2 := by
    dsimp [J,A]; field_simp [show 1+2*t≠0 by linarith]
  rw [←hJ,abs_mul,abs_of_pos hA]
  calc
    _ ≤ A*(C*((F.b 0)^2+(F.b 1)^2)) := mul_le_mul_of_nonneg_left (h F hb c s hc) hA.le
    _ = _ := by ring

end Petersen.MixedHalfTurn
