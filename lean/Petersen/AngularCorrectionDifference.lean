import Petersen.AssembledSecondDifference
import Petersen.AngularGaugeReduction

/-! # Linear angular curvature of changes to the actual quadratic correction tensor -/

noncomputable section
namespace Petersen.GaugeComparison
open AngularVariation AngularChart FlatCoordinates Background Perturbation MetricFamily Filter Topology Manifold
open scoped ContDiff Matrix
local notation "T" => Background.Total

def ChartRealizes {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (a : Amplitudes)
    (f : Petersen.Total → CorrectionValues) (G : Family) : Prop :=
  ∀ᶠ s in 𝓝 0, ∀ x U V,
    let p := sphereParam hp x
    let A := mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) x
    G (s,x) U V=assembled ht a f s p (A U) (A V)

theorem exists_angular_realization {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (a : Amplitudes) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) :
    ∃ G : Family,ContDiff ℝ ∞ G ∧ ChartRealizes hp ht a f G := by
  obtain ⟨g,_,_,hg,_,hreg⟩:=smooth_deformation ht a hf
  obtain ⟨G,hG,he⟩:=hreg (sphereParam hp) (sphereParam_smooth hp)
  refine ⟨G,hG,?_⟩
  filter_upwards [hg] with q hq x U V
  exact (congrFun (congrFun (congrFun (he q) x) U) V).trans (hq _ _ _)

theorem ChartRealizes.background {P : T} {b : Vec} {hp : Equatorial P b} {t : ℝ} {ht : 0<t} {a : Amplitudes}
    {f : Petersen.Total → CorrectionValues} {G : Family} (hG : ChartRealizes hp ht a f G) :
    slice G 0=tensor (metricField P b t) := by
  funext x U V
  rw [slice,hG.self_of_nhds x U V,assembled_zero]
  exact (actual_metric hp ht x U V).symm

theorem ChartRealizes.first_difference {P : T} {b : Vec} {hp : Equatorial P b} {t : ℝ} {ht : 0<t} {a : Amplitudes}
    {f g : Petersen.Total → CorrectionValues} {G H : Family}
    (hG : ChartRealizes hp ht a f G) (hH : ChartRealizes hp ht a g H)
    (hf : SmoothCorrections f) (hg : SmoothCorrections g) (hsmG : ContDiff ℝ ∞ G) (hsmH : ContDiff ℝ ∞ H) :
    ∀ x U V,slice (firstDifference G H) 0 x U V=0 := by
  intro x U V
  have hj {F I} (hF : ChartRealizes hp ht a F I) (hs : ContDiff ℝ ∞ I) (hFsm : SmoothCorrections F) := by
    let A : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) x
    let p := sphereParam hp x
    have he : (fun s=>I (s,x) U V) =ᶠ[𝓝 0] fun s=>assembled ht a F s p (A U) (A V) := hF.mono fun _ h=>h x U V
    have h := ((Expression.entry U V).parameter_deriv hs 0 x).deriv
    simp only [Expression.spatial,slice] at h
    exact h.symm.trans (he.deriv_eq.trans (assembled_first ht a F hFsm p (A U) (A V)))
  change timeD G (0,x) U V-timeD H (0,x) U V=0
  rw [hj hG hsmG hf,hj hH hsmH hg,sub_self]

theorem ChartRealizes.angular_difference {P : T} {b : Vec} {hp : Equatorial P b} {t : ℝ} {ht : 0<t} {a : Amplitudes}
    {f g : Petersen.Total → CorrectionValues} {G H : Family}
    (hG : ChartRealizes hp ht a f G) (hH : ChartRealizes hp ht a g H)
    (hf : SmoothCorrections f) (hg : SmoothCorrections g) (hsmG : ContDiff ℝ ∞ G) (hsmH : ContDiff ℝ ∞ H)
    (q U V : Angle) :
    let p := sphereParam hp (angleInclude q)
    let Q := torusPoint P b q
    let u := angular Q b U.1 U.2
    let v := angular Q b V.1 V.2
    angularCoefficient G 0 angleInclude U V q-angularCoefficient H 0 angleInclude U V q=
      second Q ht a (f p) u v-second Q ht a (g p) u v := by
  dsimp only
  let x:=angleInclude q
  let D : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) x
  let p:=sphereParam hp x
  let Q:=torusPoint P b q
  have he {F I} (hF : ChartRealizes hp ht a F I) (hs : ContDiff ℝ ∞ I) :
      angularCoefficient I 0 angleInclude U V q=iteratedDeriv 2 (fun s=>assembled ht a F s p (D (angleInclude U)) (D (angleInclude V))) 0/2 := by
    have he : (fun s=>I (s,x) (angleInclude U) (angleInclude V)) =ᶠ[𝓝 0] fun s=>assembled ht a F s p (D (angleInclude U)) (D (angleInclude V)) := hF.mono fun _ h=>h _ _ _
    have hd := (Expression.entry (angleInclude U) (angleInclude V)).parameter_second hs 0 x
    simp only [Expression.spatial,slice] at hd
    simp only [angularCoefficient,zero_add]
    exact congrArg (·/2) (hd.symm.trans (he.iteratedDeriv_eq 2))
  have hD (v : Angle) : Cheeger.ambientD p (D (angleInclude v))=angular Q b v.1 v.2 :=
    (sphereParam_differential hp x (angleInclude v)).trans (angular_differential hp (angleVector q) (angleVector v))
  have hP : Cheeger.ambientPoint p=Q := sphereParam_ambient hp x
  rw [he hG hsmG,he hH hsmH,assembled_second_difference ht a hf hg,hD,hD,hP]

def diagonalWeight (A B : ℝ) (b : Vec) (v : CorrectionValues) :=
  A^2*(ex ⬝ᵥ b)^2*v.faa+B^2*(ey ⬝ᵥ b)^2*v.fbb+2*A*B*(ex ⬝ᵥ b)*(ey ⬝ᵥ b)*v.fab

private theorem diagonal_entries {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (A B : ℝ) (f : CorrectionValues) :
    let K:=second P ht ⟨A,B,0,0⟩ f
    let w:=diagonalWeight A B b f
    K (frameX P b) (frameX P b)=w/(4*(1+2*t)^2) ∧
    K (frameY P b) (frameY P b)=w/4 ∧ K (frameX P b) (frameY P b)=w/(4*(1+2*t)) := by
  have h:=vertical_entries hp ht
  obtain ⟨hxx,hyy,hxy⟩:=h ex ex
  obtain ⟨hxx',hyy',hxy'⟩:=h ey ey
  obtain ⟨hxx'',hyy'',hxy''⟩:=h ex ey
  dsimp only
  simp [second,diagonalWeight,hxx,hyy,hxy,hxx',hyy',hxy',hxx'',hyy'',hxy'']
  refine ⟨?_,?_,?_⟩ <;> field_simp [show 1+2*t≠0 by linarith]

/-- The single scalar whose angular Fourier operator is the full A,B
correction. Its three summands retain their normal-axis and amplitude factors. -/
def diagonalScalar {P : T} {b : Vec} (hp : Equatorial P b) (A B : ℝ)
    (f g : Petersen.Total → CorrectionValues) (q : Angle) :=
  let p:=sphereParam hp (angleInclude q)
  diagonalWeight A B b (f p)-diagonalWeight A B b (g p)

theorem diagonalScalar_smooth {P : T} {b : Vec} (hp : Equatorial P b) (A B : ℝ)
    {f g : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) (hg : SmoothCorrections g) :
    ContDiff ℝ ∞ (diagonalScalar hp A B f g) := by
  let r : Angle → Petersen.Total := sphereParam hp ∘ angleInclude
  have hr : ContMDiff 𝓘(ℝ,Angle) totalModel ∞ r := (sphereParam_smooth hp).comp angleInclude.contDiff.contMDiff
  have h {F : Petersen.Total → CorrectionValues} (hF : SmoothCorrections F) :
      ContDiff ℝ ∞ (fun q=>diagonalWeight A B b (F (r q))) := by
    have haa:=contMDiff_iff_contDiff.mp (hF.faa.comp hr)
    have hbb:=contMDiff_iff_contDiff.mp (hF.fbb.comp hr)
    have hab:=contMDiff_iff_contDiff.mp (hF.fab.comp hr)
    exact (((contDiff_const.mul haa).add (contDiff_const.mul hbb)).add (contDiff_const.mul hab))
  exact (h hf).sub (h hg)

theorem diagonal_principal {P : T} {b : Vec} {hp : Equatorial P b} {t : ℝ} {ht : 0<t} {A B : ℝ}
    {f g : Petersen.Total → CorrectionValues} {G H : Family}
    (hG : ChartRealizes hp ht ⟨A,B,0,0⟩ f G) (hH : ChartRealizes hp ht ⟨A,B,0,0⟩ g H)
    (hf : SmoothCorrections f) (hg : SmoothCorrections g) (hsmG : ContDiff ℝ ∞ G) (hsmH : ContDiff ℝ ∞ H) :
    principalCurvature (slice (secondDifference G H) 0) 0 (angleInclude X) (angleInclude Y)/2=
      Fourier.realCorrection t (diagonalScalar hp A B f g) 0 := by
  let Δ (U V : Angle) := angularCoefficient G 0 angleInclude U V-angularCoefficient H 0 angleInclude U V
  let F := diagonalScalar hp A B f g
  have hvals (r : Angle) : Δ X X r=F r/(4*(1+2*t)^2) ∧ Δ Y Y r=F r/4 ∧ Δ X Y r=F r/(4*(1+2*t)) := by
    let p:=sphereParam hp (angleInclude r)
    let Q:=torusPoint P b r
    have hQ : Equatorial Q b := equatorial_param hp (angleVector r)
    have he := hG.angular_difference hH hf hg hsmG hsmH r
    have hfr:=diagonal_entries hQ ht A B (f p)
    have hgr:=diagonal_entries hQ ht A B (g p)
    have heX : Δ X X r=second Q ht ⟨A,B,0,0⟩ (f p) (frameX Q b) (frameX Q b)-second Q ht ⟨A,B,0,0⟩ (g p) (frameX Q b) (frameX Q b) := he X X
    have heY : Δ Y Y r=second Q ht ⟨A,B,0,0⟩ (f p) (frameY Q b) (frameY Q b)-second Q ht ⟨A,B,0,0⟩ (g p) (frameY Q b) (frameY Q b) := he Y Y
    have heZ : Δ X Y r=second Q ht ⟨A,B,0,0⟩ (f p) (frameX Q b) (frameY Q b)-second Q ht ⟨A,B,0,0⟩ (g p) (frameX Q b) (frameY Q b) := he X Y
    rw [heX,heY,heZ,hfr.1,hfr.2.1,hfr.2.2,hgr.1,hgr.2.1,hgr.2.2]
    simp [F,diagonalScalar,sub_div,p]
  have hx : Δ X X=(1/(4*(1+2*t)^2)) • F := funext fun q=>by simpa only [Pi.smul_apply,smul_eq_mul,one_div,div_eq_inv_mul,mul_one] using (hvals q).1
  have hy : Δ Y Y=((1:ℝ)/4) • F := funext fun q=>by simpa only [Pi.smul_apply,smul_eq_mul,one_div,div_eq_inv_mul,mul_one] using (hvals q).2.1
  have hz : Δ X Y=(1/(4*(1+2*t))) • F := funext fun q=>by simpa only [Pi.smul_apply,smul_eq_mul,one_div,div_eq_inv_mul,mul_one] using (hvals q).2.2
  have hh:=angular_principal hsmG hsmH 0 angleInclude 0
  simp only [map_zero,add_zero] at hh
  rw [hh]
  change operator (Δ X X) (Δ Y Y) (Δ X Y) 0=_
  rw [hx,hy,hz,vertical_operator ht 1 F ((diagonalScalar_smooth hp A B hf hg).of_le (by decide)),one_mul]

end Petersen.GaugeComparison
