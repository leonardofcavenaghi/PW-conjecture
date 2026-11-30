import Petersen.FixedLatitudeGrowth
import Petersen.FixedLatitudeJets
import Petersen.AreaNormalization
import Petersen.ReducedFirstVariation
import Petersen.AngularGraphMinimum

/-! # Angular curvature numerators and reduced sectional curvature on moving latitude slices -/

noncomputable section
open Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.FixedLatitude
open Background BackgroundCurvature Background.LatitudeSlice CompactPlanes DiagonalAxes AngularChart Antipodal
local notation "Frame" => Background.LatitudeSlice.Axes
local notation "P₀" => Certificate.CheegerCurvature.center

private theorem background_sec_nonneg {t : ℝ} (ht : 0<t) {g : ℝ → TotalMetric}
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) (v : PlaneFrame) :
    0≤sectional (g 0) v := by
  have hG : chartMetric (g 0) v.p=chartMetric (Cheeger.totalMetric ht) v.p :=
    funext fun _ => funext fun _ => funext fun _ => hbg _ _ _
  apply div_nonneg _ (areaSq_pos _ _).le
  simpa only [curvatureNumerator,hG] using BackgroundTime.intrinsic_nonneg ht v.p v.X v.Y

theorem fixedSec_differential_zero {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (F : Frame)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hflat : ∀ v : PlaneFrame, curvatureNumerator (Cheeger.totalMetric ht) v.p v.X v.Y=0 →
      HasDerivAt (fun q => sectional (g q) v) 0 0) :
    fderiv ℝ (fixedSec g F.rotation h) (0,0)=0 := by
  let u := fixedSec g F.rotation h
  let p := plane F.rotation h 0
  have hu := (fixed_smooth hg F.rotation h).2
  have hz : u (0,0)=0 := fixedSec_zero ht h F hbg
  have hn : ∀ z : Normal, 0≤u (0,z) := fun z => background_sec_nonneg ht hbg _
  have hmin : IsLocalMin (fun z => u (0,z)) 0 := .of_forall fun z => hz.le.trans (hn z)
  have hs0 : sectional (Cheeger.totalMetric ht) p=0 := fixedSec_zero ht h F (g:=fun _ => Cheeger.totalMetric ht) (fun _ _ _ => rfl)
  have hzero : curvatureNumerator (Cheeger.totalMetric ht) p.p p.X p.Y=0 :=
    (div_eq_zero_iff.mp hs0).resolve_right (areaSq_pos _ _).ne'
  let D := fderiv ℝ u (0,0)
  have htime : D (1,0)=0 := by
    have hd := ((hu.differentiable (by simp) (0,0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 (0:Normal))))
    exact hd.unique (hflat p hzero)
  have hnorm (z : Normal) : D (0,z)=0 := by
    have he := (normalDifferential_eq hu (0:ℝ) (0:Normal)).trans hmin.fderiv_eq_zero
    exact congrArg (fun L : Normal →L[ℝ] ℝ => L z) he
  apply ContinuousLinearMap.ext
  rintro ⟨s,z⟩
  change D (s,z)=0
  rw [show ((s,z):Pair)=s • ((1:ℝ),(0:Normal))+(0,z) by simp,map_add,map_smul,htime,hnorm,smul_zero,add_zero]

/-- A stationary numerator in the angular frame has the moving sectional
quadratic coefficient times its initial squared area. At a zero minimum
of that quadratic on the valid flags, the same relation holds for the cubic. -/
theorem angular_stationary_jets_critical {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (hb : b≠0) (F : Frame)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g) (M : SectionalMinimum ht g F.rotation a b)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hflat : ∀ v : PlaneFrame, curvatureNumerator (Cheeger.totalMetric ht) v.p v.X v.Y=0 →
      HasDerivAt (fun q => sectional (g q) v) 0 0)
    {ψ : ℝ → Normal} (hψ : ContDiffAt ℝ 4 ψ 0) (hψ₀ : ψ 0=0)
    (hstat : ∀ᶠ q in 𝓝 0, normalDifferential (fixedArea g F.rotation h * fixedSec g F.rotation h) (q,ψ q)=0) :
    let hp := rotated_equatorial F (center_equatorial h)
    let N := fun q => angleNum hp g (q,angularTilt (ψ q))
    let Q := partialTime 2 M.value (0,centralFlag a b)
    iteratedDeriv 2 N 0=1/(1+2*t)*Q ∧
      (Q=0 → CriticalOnFlags (fun f => partialTime 2 M.value (0,f)) (centralFlag a b) →
        iteratedDeriv 3 N 0=1/(1+2*t)*partialTime 3 M.value (0,centralFlag a b)) := by
  let A := fixedArea g F.rotation h
  let u := fixedSec g F.rotation h
  have hA : ContDiff ℝ ∞ A := (fixed_smooth hg F.rotation h).1
  have hu : ContDiff ℝ ∞ u := (fixed_smooth hg F.rotation h).2
  have hH := generic_hessian ht h hb F hg hbg
  have hi : Function.Injective (normalHessian u (0,0)) := by obtain ⟨e,he⟩ := hH; rw [← he]; exact e.injective
  have hdu := fixedSec_differential_zero ht h F hg hbg hflat
  have h₀ : normalDifferential u (0,0)=0 := by simp only [normalDifferential,u,hdu,ContinuousLinearMap.zero_comp]
  obtain ⟨φ,hφ,hφ₀,he⟩ := smooth_stationary_representative hu 0 h₀ hH
  have htφ : Tendsto (fun q : ℝ => (q,φ q)) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [id_eq,hφ₀] using (continuous_id.prodMk hφ.continuous).tendsto (0:ℝ)
  have hs : ∀ᶠ q in 𝓝 0, normalDifferential u (q,φ q)=0 := (htφ.eventually he).mono fun _ h => h.mpr rfl
  have hinj : Function.Injective (fderiv ℝ (fderiv ℝ (fun v => u (0,v))) 0) := (normalHessian_eq_slice hu 0 0) ▸ hi
  have hj := sectional_stationary_jets_critical ht h F.rotation hg M hbg (M.first_zero ht hbg hflat) hinj (hφ.contDiffAt.of_le (by decide)) hφ₀ hs
  have hval : A (0,0)=1/(1+2*t) := fixedArea_origin ht h F.rotation hbg
  have hApos : A (0,0)≠0 := (mul_pos (by norm_num : (0:ℝ)<4) (areaSq_pos _ _)).ne'
  have hjet := reduced_area_coefficients_at hA hu (hφ.contDiffAt.of_le (by decide)) hψ hφ₀ hψ₀ hApos
    (fixedSec_zero ht h F hbg) hdu hi hs hstat
  have heq : (fun q => angleNum (rotated_equatorial F (center_equatorial h)) g (q,angularTilt (ψ q)))=
      fun q => (A*u) (q,ψ q) := funext fun q => angleNum_tilt h F g q (ψ q)
  dsimp only
  rw [heq]
  refine ⟨hjet.1.trans (congrArg₂ Mul.mul hval hj.1),fun hz hnonneg => ?_⟩
  have hcrit := hj.2 hnonneg
  exact (hjet.2 (hj.1.trans hz)).trans (congrArg₂ Mul.mul hval hcrit)

theorem angular_stationary_jets {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (hb : b≠0) (F : Frame)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g) (M : SectionalMinimum ht g F.rotation a b)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hflat : ∀ v : PlaneFrame, curvatureNumerator (Cheeger.totalMetric ht) v.p v.X v.Y=0 →
      HasDerivAt (fun q => sectional (g q) v) 0 0)
    {ψ : ℝ → Normal} (hψ : ContDiffAt ℝ 4 ψ 0) (hψ₀ : ψ 0=0)
    (hstat : ∀ᶠ q in 𝓝 0, normalDifferential (fixedArea g F.rotation h * fixedSec g F.rotation h) (q,ψ q)=0) :
    let hp := rotated_equatorial F (center_equatorial h)
    let N := fun q => angleNum hp g (q,angularTilt (ψ q))
    let Q := partialTime 2 M.value (0,centralFlag a b)
    iteratedDeriv 2 N 0=1/(1+2*t)*Q ∧
      (Q=0 → (∀ᶠ f in 𝓝 (centralFlag a b), f∈validFlags → 0≤partialTime 2 M.value (0,f)) →
        iteratedDeriv 3 N 0=1/(1+2*t)*partialTime 3 M.value (0,centralFlag a b)) := by
  have hj := angular_stationary_jets_critical ht h hb F hg M hbg hflat hψ hψ₀ hstat
  exact ⟨hj.1,fun hz hm => hj.2 hz (criticalOnFlags_of_min (hm.mono (fun _ h h' => hz.le.trans (h h'))))⟩

end Petersen.FixedLatitude
