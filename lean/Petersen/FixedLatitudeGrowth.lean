import Petersen.FixedLatitudeArea

/-! # Positive fixed-base sectional Hessian at every generic phase -/

noncomputable section
open Filter Topology Matrix
open scoped Matrix ContDiff
namespace Petersen.FixedLatitude
open Background BackgroundCurvature Background.LatitudeSlice CompactPlanes DiagonalAxes AngularChart Antipodal
local notation "P₀" => Certificate.CheegerCurvature.center
local notation "Frame" => Background.LatitudeSlice.Axes

/-- The manuscript's full fixed-base numerator, parametrized by its own
four vertical slopes. -/
def angleNum {P : Background.Total} {b : Vec} (hb : Equatorial P b) (g : ℝ → TotalMetric) (q : ℝ × E₄) :=
  coordinateCurvature (paramTensor (g q.1) (sphereParam hb)) 0 (longitudeX,q.2.1) (longitudeY,q.2.2)

theorem angleNum_tilt {a b : ℝ} (h : a^2+b^2=1) (F : Frame) (g : ℝ → TotalMetric) (s : ℝ) (v : Normal) :
    angleNum (rotated_equatorial F (center_equatorial h)) g (s,angularTilt v)=
      fixedArea g F.rotation h (s,v)*fixedSec g F.rotation h (s,v) :=
  angularGraph_eq_area_sectional h F (g s) v

theorem angleNum_background {t : ℝ} (ht : 0<t) {g : ℝ → TotalMetric}
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    {P : Background.Total} {b : Vec} (hp : Equatorial P b) (v : E₄) :
    angleNum hp g (0,v)=normalGraph (metricField P b t) 0 longitudeX longitudeY v := by
  have he : paramTensor (g 0) (sphereParam hp)=FlatCoordinates.tensor (metricField P b t) := by
    funext x X Y
    exact (hbg _ _ _).trans (actual_metric hp ht x X Y).symm
  change coordinateCurvature (paramTensor (g 0) _) _ _ _=_
  rw [he]; rfl

theorem fixedSec_zero {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (F : Frame) {g : ℝ → TotalMetric}
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) :
    fixedSec g F.rotation h 0=0 := by
  let hp := rotated_equatorial F (center_equatorial h)
  have he := angleNum_tilt h F g 0 0
  rw [map_zero,angleNum_background ht hbg,background_central_zero hp ht] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (by norm_num) (areaSq_pos _ _).ne')

/-- At a generic phase the spatial Hessian of the genuine fixed-base
sectional curvature is invertible, at every positive Cheeger time. -/
theorem generic_hessian {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (hb : b≠0) (F : Frame)
    {g : ℝ → TotalMetric} (hg : ChartsRegular g)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) :
    (normalHessian (fixedSec g F.rotation h) (0,0)).IsInvertible := by
  let hp := rotated_equatorial F (center_equatorial h)
  have hgen : ((move F.linear (P₀ a b)).1 ⬝ᵥ (move F.linear (P₀ a b)).2)^2<1 := by
    change (F.linear (P₀ a b).1 ⬝ᵥ F.linear (P₀ a b).2)^2<1
    rw [F.preserves_dot]
    have hpos := sq_pos_of_ne_zero hb
    rw [show (P₀ a b).1 ⬝ᵥ (P₀ a b).2=a by simp [Certificate.CheegerCurvature.center]]
    linarith
  have hgrowth := background_growth hp ht hgen
  let A := fixedArea g F.rotation h
  let u := fixedSec g F.rotation h
  have hA := (fixed_smooth hg F.rotation h).1
  have hu := (fixed_smooth hg F.rotation h).2
  have hz : u (0,0)=0 := fixedSec_zero ht h F hbg
  let B := A (0,0)+1
  have hApos (p : Pair) : 0<A p := mul_pos (by norm_num) (areaSq_pos ..)
  have hB : 0<B := by dsimp [B]; linarith [hApos (0,0)]
  apply normalHessian_invertible_of_growth hu
  intro v hv
  have hx : angularTilt v≠0 := fun he => hv (angularTilt.injective (he.trans angularTilt.map_zero.symm))
  obtain ⟨c,hc,hpow⟩ := hgrowth.quadratic _ hx
  have hline : Tendsto (fun s : ℝ => ((0:ℝ),s • v)) (𝓝 0) (𝓝 (0,0)) := by
    simpa using ((continuous_const (y:=(0:ℝ))).prodMk (continuous_id.smul (continuous_const (y:=v)))).tendsto (0:ℝ)
  have hab : ∀ᶠ p in 𝓝 ((0:ℝ),(0:Normal)), A p<B :=
    hA.continuous.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  refine ⟨c/B,div_pos hc hB,?_⟩
  filter_upwards [hline.eventually hab,hpow] with s hs hr
  rw [background_central_zero hp ht,sub_zero,←angleNum_background ht hbg hp,←map_smul,angleNum_tilt] at hr
  change c*s^2 ≤ A (0,s • v)*u (0,s • v) at hr
  change c/B*s^2 ≤ u (0,s • v)-u (0,0)
  rw [hz,sub_zero,div_mul_eq_mul_div,div_le_iff₀ hB,mul_comm _ B]
  apply hr.trans (mul_le_mul_of_nonneg_right hs.le _)
  exact nonneg_of_mul_nonneg_right (le_trans (mul_nonneg hc.le (sq_nonneg _)) hr) (hApos _)

end Petersen.FixedLatitude
