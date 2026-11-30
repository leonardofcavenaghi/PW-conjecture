import Petersen.LatitudeMovingMinimum
import Petersen.LatitudeSectional

/-! # Moving minima of the area-normalized intrinsic sectional curvature -/

noncomputable section
open Filter Topology Set Matrix Metric
open scoped Matrix ContDiff
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice

/-- The rotated latitude slice as an independent frame on the actual manifold. -/
def rotatedPlane {t : ℝ} (ht : 0<t) (R : Orthogonal) {c s : ℝ} (h : c^2+s^2=1) (z : Normal) : PlaneFrame :=
  let p := sphereBase h z
  let V := timeFrame ht h z
  let J := tangentChange R p
  ⟨totalMap R p,J V.1,J V.2,by
    have hi := (timePlane ht h z).independent.map' J.toLinearMap (LinearMap.ker_eq_bot.mpr J.injective)
    have he : J ∘ ![(timePlane ht h z).X,(timePlane ht h z).Y] = ![J V.1,J V.2] := by funext i; fin_cases i <;> rfl
    exact he ▸ hi⟩

def sliceSectional {t : ℝ} (ht : 0<t) (g : TotalMetric) (R : Orthogonal) {c s : ℝ} (h : c^2+s^2=1)
    (z : Normal) := sectional g (rotatedPlane ht R h z)

private def frameArea (g : TotalMetric) (p : Petersen.Total) (X Y : E₄) :=
  g.inner p X X * g.inner p Y Y - (g.inner p X Y)^2

private theorem area_germ {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : A → TotalMetric}
    (hg : ChartsRegular g) (p₀ : Petersen.Total) :
    ∃ (K : A × Background.Total × Background.Total × Background.Total → ℝ) (U : Set Background.Total),
      ContDiff ℝ ∞ K ∧ U ∈ 𝓝 (Cheeger.ambientPoint p₀) ∧ ∀ p, Cheeger.ambientPoint p∈U →
        ∀ q X Y, K (q,Cheeger.ambientPoint p,Cheeger.ambientD p X,Cheeger.ambientD p Y)=frameArea (g q) p X Y := by
  obtain ⟨_,B,U,_,hB,hU,he⟩ := ambient_germs hg p₀
  let K := fun v : A × Background.Total × Background.Total × Background.Total =>
    B (v.1,v.2.1,v.2.2.1,v.2.2.1)*B (v.1,v.2.1,v.2.2.2,v.2.2.2)-(B v)^2
  refine ⟨K,U,?_,hU,?_⟩
  · dsimp [K]; fun_prop
  · intro p hp q X Y
    exact congrArg₂ Sub.sub (congrArg₂ Mul.mul (he p hp q X X).2 (he p hp q Y Y).2)
      (congrArg (fun w : ℝ => w^2) (he p hp q X Y).2)

theorem timed_sectional_slice_field {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {g : A → TotalMetric} (hg : ChartsRegular g) {t : A → ℝ} (hs : ContDiff ℝ ∞ t) (ht : ∀ v,0<t v) (S : Orthogonal) {c₀ s₀ : ℝ}
    (h₀ : c₀^2+s₀^2=1) :
    ∃ u : SliceParameters A × Normal → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᶠ w in 𝓝 (sliceCenter c₀ s₀,(0:Normal)), ∀ (F : Axes) (h : w.1.2.2.2.1^2+w.1.2.2.2.2^2=1),
        w.1.2.1=F.p → w.1.2.2.1=F.b → u w=sliceSectional (ht w.1.1) (g w.1.1) (F.rotation.trans S) h w.2 := by
  let w₀ : SliceParameters A × Normal := (sliceCenter c₀ s₀,0)
  obtain ⟨N,hN,hNe⟩ :=
    pull_ambient_to_timed_slices (T:=fun v => curvatureNumerator (g v)) (ambient_germ hg) hs ht S h₀
  obtain ⟨D,hD,hDe⟩ := pull_ambient_to_timed_slices (T:=fun a => frameArea (g a)) (area_germ hg) hs ht S h₀
  have hpos : 0<D w₀ := by
    have he : D w₀=areaSq (g 0) (rotatedPlane (ht 0) (originAxes.rotation.trans S) h₀ 0) :=
      hDe.self_of_nhds originAxes h₀ rfl rfl
    rw [he]; exact areaSq_pos _ _
  have hreg : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ (N/D) w :=
    (hD.continuous.continuousAt.eventually_ne hpos.ne').mono fun _ hw => hN.contDiffAt.div hD.contDiffAt hw
  obtain ⟨u,hu,heu⟩ := RotationExpansion.smooth_extension _ w₀ hreg
  refine ⟨u,hu,?_⟩
  filter_upwards [heu,hNe,hDe] with w hw hNw hDw F h hp hb
  change u w=sliceNumerator (ht w.1.1) (g w.1.1) (F.rotation.trans S) h w.2 / areaSq (g w.1.1) (rotatedPlane (ht w.1.1) (F.rotation.trans S) h w.2)
  exact hw.trans (congrArg₂ HDiv.hDiv (hNw F h hp hb) (hDw F h hp hb))

theorem sectional_slice_field {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {g : A → TotalMetric} (hg : ChartsRegular g) {t : ℝ} (ht : 0<t) (S : Orthogonal) {c₀ s₀ : ℝ}
    (h₀ : c₀^2+s₀^2=1) :
    ∃ u : SliceParameters A × Normal → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᶠ w in 𝓝 (sliceCenter c₀ s₀,(0:Normal)), ∀ (F : Axes) (h : w.1.2.2.2.1^2+w.1.2.2.2.2^2=1),
        w.1.2.1=F.p → w.1.2.2.1=F.b → u w=sliceSectional ht (g w.1.1) (F.rotation.trans S) h w.2 :=
  timed_sectional_slice_field hg contDiff_const (fun _ => ht) S h₀

theorem sectional_background {A : Type*} [Zero A] {g : A → TotalMetric} {t : ℝ} (ht : 0<t)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) (R : Orthogonal)
    {c s : ℝ} (h : c^2+s^2=1) (z : Normal) : sliceSectional ht (g 0) R h z=timeSec ht h z := by
  let p := sphereBase h z
  have he (X Y : E₄) : (g 0).inner (totalMap R p) (tangentChange R p X) (tangentChange R p Y) =
      (Cheeger.totalMetric ht).inner p X Y := by
    rw [hbg,Cheeger.totalMetric_inner,Cheeger.totalMetric_inner]
    simp only [Cheeger.totalPair,ambient_totalMap,ambientD_orthogonal,metric_orthogonal]
  change sliceNumerator ht (g 0) R h z / _ = intrinsicTimeSlice ht h z / _
  rw [slice_background ht hbg]
  congr 1
  unfold areaSq
  exact congrArg₂ Sub.sub (congrArg₂ Mul.mul (he _ _) (he _ _)) (congrArg (fun x : ℝ => x^2) (he _ _))

theorem sectional_hessian_invertible {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) :
    (fderiv ℝ (fderiv ℝ (timeSec ht h)) 0).IsInvertible := by
  let H := fderiv ℝ (fderiv ℝ (timeSec ht h)) 0
  have hi : Function.Injective H := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    have he := timeSec_hessian_lower ht h v
    change _ ≤ H v v at he
    rw [hv,ContinuousLinearMap.zero_apply] at he
    exact (by have hs := normalSize_pos hn; positivity : 0 < min 1 (t^3)*normalSize v/(6*(1+2*t))).not_ge he
  have hd : Module.finrank ℝ Normal=Module.finrank ℝ (Normal →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜:=ℝ) (E:=Normal) (F':=ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f:=H.toLinearMap)).mp hi
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap ⟨hi,hb⟩).toContinuousLinearEquiv,rfl⟩

/-- The actual sectional curvature on the sphere-product planes has a smooth
moving minimizer on a fixed normal ball, jointly in all deformation parameters,
axes, and phase, including the diagonal and antidiagonal. -/
theorem moving_sectional_minimum {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {g : A → TotalMetric} (hg : ChartsRegular g) {t : ℝ} (ht : 0<t)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (S : Orthogonal) {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1) :
    ∃ (u : SliceParameters A × Normal → ℝ) (φ : SliceParameters A → Normal) (r : ℝ),
      ContDiff ℝ ∞ u ∧ 0<r ∧ φ (sliceCenter c₀ s₀)=0 ∧ ContDiffAt ℝ ∞ φ (sliceCenter c₀ s₀) ∧
      ∀ᶠ a in 𝓝 (sliceCenter c₀ s₀), φ a∈ball 0 r ∧
        IsMinOn (fun z => u (a,z)) (closedBall 0 r) (φ a) ∧
        ∀ (F : Axes) (h : a.2.2.2.1^2+a.2.2.2.2^2=1), a.2.1=F.p → a.2.2.1=F.b →
          (∀ z∈closedBall 0 r, u (a,z)=sliceSectional ht (g a.1) (F.rotation.trans S) h z) ∧
          IsMinOn (sliceSectional ht (g a.1) (F.rotation.trans S) h) (closedBall 0 r) (φ a) := by
  let a₀ : SliceParameters A := sliceCenter c₀ s₀
  obtain ⟨u,hu,he⟩ := sectional_slice_field hg ht S h₀
  have htend : Tendsto (fun z : Normal => (a₀,z)) (𝓝 0) (𝓝 (a₀,0)) := (continuous_const.prodMk continuous_id).tendsto _
  have hslice : (fun z => u (a₀,z)) =ᶠ[𝓝 0] timeSec ht h₀ := by
    filter_upwards [htend.eventually he] with z hz
    exact (hz originAxes h₀ rfl rfl).trans (sectional_background ht hbg _ h₀ z)
  have hH : (normalHessian u (a₀,0)).IsInvertible := by
    rw [normalHessian_eq_slice hu,(hslice.fderiv (𝕜:=ℝ)).fderiv_eq]
    exact sectional_hessian_invertible ht h₀
  have hstrict : ∀ᶠ z in 𝓝 (0:Normal), z≠0 → u (a₀,0)<u (a₀,z) := by
    filter_upwards [hslice,strict_near_zero ht h₀] with z hz hpos hn
    rw [show u (a₀,0)=_ from hslice.eq_of_nhds,hz]
    change intrinsicTimeSlice ht h₀ 0 / _ < intrinsicTimeSlice ht h₀ z / _
    rw [intrinsicTimeSlice_zero,zero_div]
    exact div_pos (hpos hn) (areaSq_pos _ _)
  obtain ⟨φ,r,hr,hφ,hsm,hm⟩ := minimum_of_slice_field (fun v R {_ _} h => sliceSectional ht (g v) R h) S u hu he hH hstrict
  exact ⟨u,φ,r,hu,hr,hφ,hsm,hm⟩

end Petersen.CompactPlanes
