import Petersen.DiagonalAxisRotation
import Petersen.IntrinsicCoordinates

/-! # Strict quadratic growth on generic fixed-base angular graph slices at every positive time -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation Matrix Antipodal AngularChart FlatCoordinates Filter Topology
open BackgroundTime
open Certificate.CheegerCurvature (center embed bracketEnergy_embed area axisMomentum)
open Certificate.BackgroundJets (dot3 cross3)
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total

theorem center_equatorial {c s : ℝ} (h : c^2+s^2=1) : Equatorial (center c s) ez := by
  constructor <;> simp [center,ez,dotProduct,Fin.sum_univ_three]
  simpa [sq] using h

theorem param_zero (p : T) (b : Vec) : AngularChart.param p b 0=p := by simp [AngularChart.param,circle]

theorem angular_deriv_center {c s : ℝ} (h : c^2+s^2=1) (u v : E₂) :
    fderiv ℝ (AngularChart.param (center c s) ez) 0 (u,v)=embed c s ![u 0,v 0,u 1,v 1] := by
  have ha:=angular_differential (center_equatorial h) 0 u
  have hb:=latitude_differential (center c s) ez 0 v
  change fderiv ℝ _ (0:E₄) (u,0)=angular (AngularChart.param (center c s) ez 0) ez (u 0) (u 1) at ha
  change fderiv ℝ _ (0:E₄) (0,v)=_ at hb
  rw [show ((u,v):E₄)=(u,0)+(0,v) by simp,map_add,ha,hb,param_zero]
  ext i <;> fin_cases i <;> simp [angular,center,ez,embed,cross_apply] <;> ring

private def firstHeight (a c : ℝ) (v : E₂) := (a-1)*(a*v 0-c*v 1)/(a*a-c*c)
private def secondHeight (a c : ℝ) (v : E₂) := (a-1)*(a*v 1-c*v 0)/(a*a-c*c)
private def bound (r k c s x y e f : ℝ) :=
  ((k*e+x)^2+(k*f-y)^2+r*((2*k*(e+c*f))^2+(2*k*s*f)^2))/2

def tiltBound (a c s : ℝ) (v : E₄) := bound ((time a)^3/4) ((a-1)/(a+1)) c s
  (firstHeight a c v.1) (secondHeight a c v.1) (firstHeight a c v.2) (secondHeight a c v.2)

theorem tiltBound_smul (a c s q : ℝ) (v : E₄) : tiltBound a c s (q • v)=q^2*tiltBound a c s v := by
  simp only [tiltBound,bound,firstHeight,secondHeight,Prod.smul_fst,Prod.smul_snd,PiLp.smul_apply,smul_eq_mul]
  ring

private theorem heights_injective {a c s : ℝ} (ha : 1<a) (h : c^2+s^2=1) {v : E₂}
    (h₁ : firstHeight a c v=0) (h₂ : secondHeight a c v=0) : v=0 := by
  have hd : a*a-c*c≠0 := (denom_pos ha (by nlinarith [sq_nonneg s])).ne'
  have hn : a-1≠0 := (sub_pos.mpr ha).ne'
  have hX := (mul_eq_zero.mp ((div_eq_zero_iff.mp h₁).resolve_right hd)).resolve_left hn
  have hY := (mul_eq_zero.mp ((div_eq_zero_iff.mp h₂).resolve_right hd)).resolve_left hn
  ext i; fin_cases i
  · exact (mul_eq_zero.mp (show (a*a-c*c)*v 0=0 by linear_combination a*hX+c*hY)).resolve_left hd
  · exact (mul_eq_zero.mp (show (a*a-c*c)*v 1=0 by linear_combination c*hX+a*hY)).resolve_left hd

theorem tiltBound_pos {a c s : ℝ} (ha : 1<a) (h : c^2+s^2=1) (hs : s≠0) {v : E₄} (hv : v≠0) : 0<tiltBound a c s v := by
  let r := (time a)^3/4
  let k := (a-1)/(a+1)
  let x := firstHeight a c v.1
  let y := secondHeight a c v.1
  let e := firstHeight a c v.2
  let f := secondHeight a c v.2
  have hr : 0<r := by dsimp [r]; have := time_pos ha; positivity
  have hk : k≠0 := div_ne_zero (sub_pos.mpr ha).ne' (by linarith)
  by_contra! hn
  change ((k*e+x)^2+(k*f-y)^2+r*((2*k*(e+c*f))^2+(2*k*s*f)^2))/2≤0 at hn
  have hplus : 0≤r*((2*k*(e+c*f))^2+(2*k*s*f)^2) := mul_nonneg hr.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hA : k*e+x=0 := by nlinarith only [hn,hplus,sq_nonneg (k*f-y),sq_nonneg (k*e+x)]
  have hB : k*f-y=0 := by nlinarith only [hn,hplus,sq_nonneg (k*f-y),sq_nonneg (k*e+x)]
  rw [hA,hB] at hn
  have h0 : (2*k*(e+c*f))^2+(2*k*s*f)^2=0 := by
    apply le_antisymm _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
    apply nonpos_of_mul_nonpos_right (a:=r) _ hr
    nlinarith only [hn]
  have hC : 2*k*(e+c*f)=0 := by nlinarith only [h0,sq_nonneg (2*k*s*f),sq_nonneg (2*k*(e+c*f))]
  have hD : 2*k*s*f=0 := by nlinarith only [h0,sq_nonneg (2*k*s*f),sq_nonneg (2*k*(e+c*f))]
  have hf := (mul_eq_zero.mp hD).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hk) hs)
  have he : e=0 := by simpa only [hf,mul_zero,add_zero] using ((mul_eq_zero.mp hC).resolve_left (mul_ne_zero (by norm_num) hk))
  rw [hf] at hB; rw [he] at hA
  exact hv (Prod.ext (heights_injective ha h (by simpa using hA) (by simpa using hB)) (heights_injective ha h he hf))

private theorem bound_embed {a c s : ℝ} (ha : 1<a) (h : c^2+s^2=1) (v : E₄) :
    let x := flat a c ![1,v.1 0,1,v.1 1]
    let y := flat a c ![-1,v.2 0,1,v.2 1]
    tiltBound a c s v ≤ bracketEnergy (center c s) (embed c s x) (embed c s y) ((time a)^3/4)/2 := by
  dsimp only
  let k := (a-1)/(a+1)
  let x := firstHeight a c v.1
  let y := secondHeight a c v.1
  let e := firstHeight a c v.2
  let f := secondHeight a c v.2
  have hx : flat a c ![1,v.1 0,1,v.1 1]=![k,x,k,y] := by ext i; fin_cases i <;> simp [BackgroundTime.flat,k,x,y,firstHeight,secondHeight]
  have hy : flat a c ![-1,v.2 0,1,v.2 1]=![-1,e,1,f] := by
    have ha' : a+1≠0 := by linarith
    ext i; fin_cases i <;> simp [BackgroundTime.flat,e,f,firstHeight,secondHeight,ha']
    field_simp [ha']; ring
  rw [hx,hy,bracketEnergy_embed h]
  have hr : 0≤(time a)^3/4 := by have := time_pos ha; positivity
  change bound _ k c s x y e f ≤ _
  simp [bound,Certificate.CheegerCurvature.frameForms,area,axisMomentum,cross3,dot3]
  nlinarith only [mul_nonneg hr (sq_nonneg (s*y*(-e-c*f)-(-x-c*y)*(s*f)))]

theorem angular_bracket_lower {a c s : ℝ} (ha : 1<a) (h : c^2+s^2=1) (v : E₄) :
    tiltBound a c s v≤normalGraph (metricField (center c s) ez (time a)) 0 longitudeX longitudeY v := by
  let t := time a
  have ht := time_pos ha
  let P := center c s
  let hp := center_equatorial h
  let ρ := sphereParam hp
  let D : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel ρ 0
  have hP : Cheeger.ambientPoint (ρ 0)=P := (sphereParam_ambient hp 0).trans (param_zero _ _)
  have hM : tensor (metricField P ez t)=paramTensor (Cheeger.totalMetric ht) ρ := by
    funext x u w
    exact actual_metric hp ht x u w
  have he (u v : E₂) : flatVector ht (ρ 0) (D (u,v))=embed c s (BackgroundTime.flat a c ![u 0,v 0,u 1,v 1]) := by
    apply (LinearEquiv.symm_apply_eq _).mpr
    rw [show (cometricEquiv (Cheeger.ambientPoint (ρ 0)) ht) _=cometricHalf _ t _ from rfl,
      hP,flat_cometric ha h,←angular_deriv_center h]
    exact sphereParam_differential hp 0 (u,v)
  change _≤coordinateCurvature (tensor (metricField P ez t)) 0 (longitudeX,v.1) (longitudeY,v.2)
  rw [hM,intrinsic_in_param _ (sphereParam_smooth hp) 0 (sphereParam_regular hp 0)]
  have lower := (intrinsic_bracketEnergy ht (ρ 0) (D (longitudeX,v.1)) (D (longitudeY,v.2))).1
  rw [hP,he,he] at lower
  exact (bound_embed ha h v).trans lower

theorem background_central_zero {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) :
    normalGraph (metricField p b t) 0 longitudeX longitudeY 0=0 := by
  have he := (even_graph_flat_stationary hp ht (0:Axes)).self_of_nhds.1
  simpa only [graph,←field_scale p b ht (evenAxes b 0) 0,zero_smul,field_zero hp ht] using he

def GloballyStrict (p : T) (b : Vec) (t : ℝ) := ∀ v : E₄,v≠0 →
  normalGraph (metricField p b t) 0 longitudeX longitudeY 0 < normalGraph (metricField p b t) 0 longitudeX longitudeY v

theorem center_growth {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) (hs : s≠0) :
    BackgroundGrowth (center c s) ez t ∧ GloballyStrict (center c s) ez t := by
  let a:=1+t⁻¹
  have ha : 1<a := by dsimp [a]; linarith [inv_pos.mpr ht]
  have ht' : time a=t := by simp [time,a]
  have hb (v : E₄) := angular_bracket_lower ha h v
  simp only [ht'] at hb
  have hz := background_central_zero (center_equatorial h) ht
  have hstrict : GloballyStrict (center c s) ez t := fun v hv=>hz ▸ (tiltBound_pos ha h hs hv).trans_le (hb v)
  refine ⟨⟨.of_forall hstrict,fun v hv=>?_⟩,hstrict⟩
  refine ⟨tiltBound a c s v,tiltBound_pos ha h hs hv,.of_forall (fun q=>?_)⟩
  rw [hz,sub_zero,mul_comm,←tiltBound_smul]
  exact hb _

/-- The Cheeger numerator grows quadratically in every nonzero graph
direction at fixed base point whenever the two sphere points are distinct
up to sign. The estimate is valid at all positive Cheeger times. -/
theorem growth_and_global {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t)
    (hgen : (p.1 ⬝ᵥ p.2)^2<1) : BackgroundGrowth p b t ∧ GloballyStrict p b t := by
  have hp' : Equatorial (p.2,p.1) b := ⟨hp.axis_unit,hp.second_unit,hp.first_unit,hp.second_perp,hp.first_perp⟩
  obtain ⟨F,δ,hpF,hbF,hδ⟩ := exists_phase hp'
  let c:=Real.cos δ
  let s:= -Real.sin δ
  have hc : c^2+s^2=1 := by simp [c,s]
  have hs : s≠0 := by
    intro hzero
    rw [hzero] at hc
    change Real.cos δ=p.2 ⬝ᵥ p.1 at hδ
    rw [dotProduct_comm p.2 p.1] at hδ
    change c=p.1 ⬝ᵥ p.2 at hδ
    nlinarith only [hc,hδ ▸ hgen]
  have hmove : move F.linear (center c s)=p := Prod.ext (congrArg Prod.snd hpF) (congrArg Prod.fst hpF)
  have hG:= field_rotate F (center c s) ez ht (0:Axes) 1
  have hzero : move F.linear (0:Axes)=0 := (F.linear.prodMap F.linear).map_zero
  rw [hmove,hbF,hzero,field_zero hp ht,field_zero (center_equatorial hc) ht] at hG
  have hg:=center_growth ht hc hs
  exact ⟨⟨by simpa only [hG] using hg.1.strict,by simpa only [hG] using hg.1.quadratic⟩,
    fun v hv=>by simpa only [hG] using hg.2 v hv⟩

theorem background_growth {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t)
    (hgen : (p.1 ⬝ᵥ p.2)^2<1) : BackgroundGrowth p b t := (growth_and_global hp ht hgen).1

end Petersen.DiagonalAxes
