import Petersen.AmbientCurvatureGerm
import Petersen.CompactSliceCoverage

/-! # Jointly smooth moving minima of the actual perturbed latitude slices -/

noncomputable section
open Filter Topology Set Matrix Metric Manifold
open scoped Matrix ContDiff
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice GaugeComparison

/-- Parameter, moving Cartesian axes, and relative phase. -/
abbrev SliceParameters (A : Type*) := A × Vec × Vec × ℝ × ℝ

def sliceCenter {A : Type*} [Zero A] (c s : ℝ) : SliceParameters A := (0,![1,0,0],north,c,s)

abbrev ChartsRegular {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (g : A → TotalMetric) :=
  ∀ r : E₄ → Petersen.Total, ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r →
    ∃ G : A × E₄ → Form, ContDiff ℝ ∞ G ∧ ∀ q, parameterSlice G q = paramTensor (g q) r

private def columns (S : Orthogonal) (p b x : Vec) : Vec :=
  ambientMap S (x 0 • p + x 1 • (b ⨯₃ p) + x 2 • b)

private def rotatePair (S : Orthogonal) (p b : Vec) (x : Background.Total) : Background.Total :=
  (columns S p b x.1,columns S p b x.2)

private theorem columns_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : Orthogonal)
    {p b x : Z → Vec} (hp : ContDiff ℝ ∞ p) (hb : ContDiff ℝ ∞ b) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun z => columns S (p z) (b z) (x z)) := by
  have hc : ContDiff ℝ ∞ (fun z => b z ⨯₃ p z) :=
    ((crossProduct : Vec →ₗ[ℝ] Vec →ₗ[ℝ] Vec).toContinuousBilinearMap.contDiff.comp hb).clm_apply hp
  apply (ambientMap S).toContinuousLinearMap.contDiff.comp
  exact ((((contDiff_pi.mp hx 0).smul hp).add ((contDiff_pi.mp hx 1).smul hc)).add ((contDiff_pi.mp hx 2).smul hb))

private theorem rotatePair_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : Orthogonal)
    {p b : Z → Vec} {x : Z → Background.Total} (hp : ContDiff ℝ ∞ p) (hb : ContDiff ℝ ∞ b) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun z => rotatePair S (p z) (b z) (x z)) :=
  (columns_smooth S hp hb hx.fst).prodMk (columns_smooth S hp hb hx.snd)

private theorem rotatePair_actual (S : Orthogonal) (F : Axes) (x : Background.Total) :
    rotatePair S F.p F.b x=ambientTotal (F.rotation.trans S) x := by
  rw [ambient_comp]
  apply Prod.ext
  · exact congrArg (ambientMap S) (F.ambient_rotation x.1).symm
  · exact congrArg (ambientMap S) (F.ambient_rotation x.2).symm

private def rawFrame {A : Type*} (S : Orthogonal) (u : SliceParameters A × Normal) : FrameData :=
  let p := u.1.2.1
  let b := u.1.2.2.1
  let c := u.1.2.2.2.1
  let s := u.1.2.2.2.2
  let z := u.2
  let k := horizontal (z 0)
  let l := height (z 0)
  (rotatePair S p b (point c s k l),rotatePair S p b (LatitudeSlice.first c s k l (z 2)),
    rotatePair S p b (LatitudeSlice.second c s k l (z 1) (z 3)))

private theorem rawFrame_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (S : Orthogonal) :
    ContDiff ℝ ∞ (rawFrame (A:=A) S) := by
  unfold rawFrame
  apply ContDiff.prodMk
  · apply rotatePair_smooth S (by fun_prop) (by fun_prop)
    apply ContDiff.prodMk
    all_goals apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [point,horizontal,height] <;>
      fun_prop (disch := first | positivity | (intro x; positivity))
  · apply ContDiff.prodMk
    all_goals
      apply rotatePair_smooth S (by fun_prop) (by fun_prop)
      apply ContDiff.prodMk
    all_goals apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [LatitudeSlice.first,LatitudeSlice.second,horizontal,height] <;>
      fun_prop (disch := first | positivity | (intro x; positivity))

private theorem cometricHalf_smooth {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {p w : Z → Background.Total}
    {t : Z → ℝ} (ht : ContDiff ℝ ∞ t) (hp : ContDiff ℝ ∞ p) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun z => cometricHalf (p z) (t z) (w z)) := by
  change ContDiff ℝ ∞ (fun z => w z + t z • Cheeger.rotationL (p z) (Cheeger.momentumL (p z) (w z)))
  exact hw.add (ht.smul ((Cheeger.rotationL.contDiff.comp hp).clm_apply
    ((Cheeger.momentumL.contDiff.comp hp).clm_apply hw)))

def originAxes : Axes := ⟨![1,0,0],north,by norm_num [lengthSq],by norm_num [north,lengthSq],by simp [north]⟩

private theorem rawFrame_base {A : Type*} (S : Orthogonal) (v : A) (F : Axes) {c s : ℝ} (h : c^2+s^2=1)
    (z : Normal) : (rawFrame S ((v,F.p,F.b,c,s),z)).1=Cheeger.ambientPoint (totalMap (F.rotation.trans S) (sphereBase h z)) := by
  rw [ambient_totalMap,sphereBase_ambient]
  apply rotatePair_actual

private theorem rawFrame_vectors {A : Type*} {t : ℝ} (ht : 0<t) (S : Orthogonal) (v : A) (F : Axes)
    {c s : ℝ} (h : c^2+s^2=1) (z : Normal) :
    let d := rawFrame S ((v,F.p,F.b,c,s),z)
    let p := sphereBase h z
    let R := F.rotation.trans S
    cometricHalf d.1 t d.2.1=Cheeger.ambientD (totalMap R p) (tangentChange R p (timeFrame ht h z).1) ∧
    cometricHalf d.1 t d.2.2=Cheeger.ambientD (totalMap R p) (tangentChange R p (timeFrame ht h z).2) := by
  dsimp only
  have flat (X : E₄) : cometricHalf (Cheeger.ambientPoint (totalMap (F.rotation.trans S) (sphereBase h z))) t
      (ambientTotal (F.rotation.trans S) (BackgroundTime.flatVector ht (sphereBase h z) X)) =
      Cheeger.ambientD (totalMap (F.rotation.trans S) (sphereBase h z)) (tangentChange (F.rotation.trans S) (sphereBase h z) X) := by
    rw [←BackgroundTime.flatVector_orthogonal,BackgroundTime.flatVector,←cometricEquiv_apply _ ht,LinearEquiv.apply_symm_apply]
  rw [rawFrame_base S v F h z]
  constructor
  · simpa only [rawFrame,rotatePair_actual,timeFrame,liftCovector_spec] using flat (timeFrame ht h z).1
  · simpa only [rawFrame,rotatePair_actual,timeFrame,liftCovector_spec] using flat (timeFrame ht h z).2

/-- Restriction of a smooth ambient observable to the actual latitude planes. -/
theorem pull_ambient_to_timed_slices {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {T : A → Petersen.Total → E₄ → E₄ → ℝ}
    (hT : ∀ p₀ : Petersen.Total, ∃ (K : A × Background.Total × Background.Total × Background.Total → ℝ)
      (U : Set Background.Total), ContDiff ℝ ∞ K ∧ U ∈ 𝓝 (Cheeger.ambientPoint p₀) ∧
      ∀ (p : Petersen.Total), Cheeger.ambientPoint p∈U → ∀ (q : A) (X Y : E₄),
        K (q,Cheeger.ambientPoint p,Cheeger.ambientD p X,Cheeger.ambientD p Y)=T q p X Y)
    {t : A → ℝ} (hs : ContDiff ℝ ∞ t) (ht : ∀ v, 0<t v) (S : Orthogonal) {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1) :
    ∃ u : SliceParameters A × Normal → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᶠ w in 𝓝 (sliceCenter c₀ s₀,(0:Normal)), ∀ (F : Axes) (h : w.1.2.2.2.1^2+w.1.2.2.2.2^2=1),
        w.1.2.1=F.p → w.1.2.2.1=F.b →
        let p := sphereBase h w.2
        let R := F.rotation.trans S
        u w=T w.1.1 (totalMap R p) (tangentChange R p (timeFrame (ht w.1.1) h w.2).1) (tangentChange R p (timeFrame (ht w.1.1) h w.2).2) := by
  let p₀ := totalMap (originAxes.rotation.trans S) (sphereBase h₀ 0)
  obtain ⟨K,U,hK,hU,he⟩ := hT p₀
  let D : SliceParameters A × Normal → FrameData := rawFrame S
  have hD : ContDiff ℝ ∞ D := rawFrame_smooth S
  let P := fun w : SliceParameters A × Normal => (D w).1
  let X := fun w : SliceParameters A × Normal => cometricHalf (P w) (t w.1.1) (D w).2.1
  let Y := fun w : SliceParameters A × Normal => cometricHalf (P w) (t w.1.1) (D w).2.2
  let Φ := fun w : SliceParameters A × Normal => (w.1.1,P w,X w,Y w)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_fst.fst.prodMk (hD.fst.prodMk
    ((cometricHalf_smooth (hs.comp contDiff_fst.fst) hD.fst hD.snd.fst).prodMk (cometricHalf_smooth (hs.comp contDiff_fst.fst) hD.fst hD.snd.snd)))
  refine ⟨K ∘ Φ,hK.comp hΦ,?_⟩
  have hp₀ : P (sliceCenter c₀ s₀,0)=Cheeger.ambientPoint p₀ := rawFrame_base S (0:A) originAxes h₀ 0
  have hPU : ∀ᶠ w in 𝓝 (sliceCenter c₀ s₀,(0:Normal)), P w∈U := hD.fst.continuous.continuousAt (by change U ∈ 𝓝 (P (sliceCenter c₀ s₀,0)); rw [hp₀]; exact hU)
  filter_upwards [hPU] with w hw F h hFp hFb
  rcases w with ⟨⟨v,p,b,c,s⟩,z⟩
  dsimp only at hFp hFb h
  subst p; subst b
  have hP := rawFrame_base S v F h z
  obtain ⟨hX,hY⟩ := rawFrame_vectors (ht v) S v F h z
  change K (v,(rawFrame S ((v,F.p,F.b,c,s),z)).1,_,_)=_
  change K (v,(rawFrame S ((v,F.p,F.b,c,s),z)).1,
    cometricHalf (rawFrame S ((v,F.p,F.b,c,s),z)).1 (t v) (rawFrame S ((v,F.p,F.b,c,s),z)).2.1,
    cometricHalf (rawFrame S ((v,F.p,F.b,c,s),z)).1 (t v) (rawFrame S ((v,F.p,F.b,c,s),z)).2.2)=_
  rw [hX,hY,hP]
  exact he _ (hP ▸ hw) v _ _

theorem pull_ambient_to_slices {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {T : A → Petersen.Total → E₄ → E₄ → ℝ}
    (hT : ∀ p₀ : Petersen.Total, ∃ (K : A × Background.Total × Background.Total × Background.Total → ℝ)
      (U : Set Background.Total), ContDiff ℝ ∞ K ∧ U ∈ 𝓝 (Cheeger.ambientPoint p₀) ∧
      ∀ (p : Petersen.Total), Cheeger.ambientPoint p∈U → ∀ (q : A) (X Y : E₄),
        K (q,Cheeger.ambientPoint p,Cheeger.ambientD p X,Cheeger.ambientD p Y)=T q p X Y)
    {t : ℝ} (ht : 0<t) (S : Orthogonal) {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1) :
    ∃ u : SliceParameters A × Normal → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᶠ w in 𝓝 (sliceCenter c₀ s₀,(0:Normal)), ∀ (F : Axes) (h : w.1.2.2.2.1^2+w.1.2.2.2.2^2=1),
        w.1.2.1=F.p → w.1.2.2.1=F.b →
        let p := sphereBase h w.2
        let R := F.rotation.trans S
        u w=T w.1.1 (totalMap R p) (tangentChange R p (timeFrame ht h w.2).1) (tangentChange R p (timeFrame ht h w.2).2) :=
  pull_ambient_to_timed_slices hT contDiff_const (fun _ => ht) S h₀

/-- A globally smooth function gives the actual curvature on every valid
slice in a joint neighborhood of deformation, axes, phase, and normal coordinate. -/
theorem slice_field {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : A → TotalMetric}
    (hg : ChartsRegular g) {t : ℝ} (ht : 0<t) (S : Orthogonal) {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1) :
    ∃ u : SliceParameters A × Normal → ℝ, ContDiff ℝ ∞ u ∧
      ∀ᶠ w in 𝓝 (sliceCenter c₀ s₀,(0:Normal)), ∀ (F : Axes) (h : w.1.2.2.2.1^2+w.1.2.2.2.2^2=1),
        w.1.2.1=F.p → w.1.2.2.1=F.b →
        u w=sliceNumerator ht (g w.1.1) (F.rotation.trans S) h w.2 :=
  pull_ambient_to_slices (T:=fun v => curvatureNumerator (g v)) (ambient_germ hg) ht S h₀

theorem slice_background {A : Type*} [Zero A] {g : A → TotalMetric} {t : ℝ} (ht : 0<t)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (R : Orthogonal) {c s : ℝ} (h : c^2+s^2=1) (z : Normal) :
    sliceNumerator ht (g 0) R h z=intrinsicTimeSlice ht h z := by
  have he (p : Petersen.Total) : chartMetric (g 0) p=chartMetric (Cheeger.totalMetric ht) p :=
    funext fun _ => funext fun _ => funext fun _ => hbg _ _ _
  unfold sliceNumerator
  calc curvatureNumerator (g 0) _ _ _ = curvatureNumerator (Cheeger.totalMetric ht) _ _ _ := by
        unfold curvatureNumerator; rw [he]
       _ = _ := intrinsic_orthogonal ht R _ _ _

theorem strict_near_zero {t c s : ℝ} (ht : 0<t) (h : c^2+s^2=1) :
    ∀ᶠ z in 𝓝 (0:Normal), z ≠ 0 → 0 < intrinsicTimeSlice ht h z := by
  have ha : ∀ᶠ z in 𝓝 (0 : Normal), |z 0|<1 :=
    ((continuous_apply (0:Fin 4)).abs.continuousAt (gt_mem_nhds (by norm_num : |(0:Normal) 0|<1)))
  filter_upwards [ha] with z hz hn
  have hp : 0<sliceEnergy c s z := by linarith only [sliceEnergy_coercive h z hz.le,normalSize_pos hn]
  apply lt_of_lt_of_le _ (intrinsicTimeSlice_comparison ht h z).1
  positivity

/-- A smooth representative and a nondegenerate strict minimum give a
smooth branch which minimizes the actual objective on a fixed normal ball. -/
theorem minimum_of_slice_field {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (T : A → (R : Orthogonal) → {c s : ℝ} → (h : c^2+s^2=1) → Normal → ℝ)
    (S : Orthogonal) {c₀ s₀ : ℝ} (u : SliceParameters A × Normal → ℝ) (hu : ContDiff ℝ ∞ u)
    (he : ∀ᶠ w in 𝓝 (sliceCenter c₀ s₀,(0:Normal)), ∀ (F : Axes) (h : w.1.2.2.2.1^2+w.1.2.2.2.2^2=1),
        w.1.2.1=F.p → w.1.2.2.1=F.b → u w=T w.1.1 (F.rotation.trans S) h w.2)
    (hH : (normalHessian u (sliceCenter c₀ s₀,0)).IsInvertible)
    (hstrict : ∀ᶠ z in 𝓝 (0:Normal), z≠0 → u (sliceCenter c₀ s₀,0)<u (sliceCenter c₀ s₀,z)) :
    ∃ (φ : SliceParameters A → Normal) (r : ℝ),
      0<r ∧ φ (sliceCenter c₀ s₀)=0 ∧ ContDiffAt ℝ ∞ φ (sliceCenter c₀ s₀) ∧
      ∀ᶠ a in 𝓝 (sliceCenter c₀ s₀), φ a∈ball 0 r ∧
        IsMinOn (fun z => u (a,z)) (closedBall 0 r) (φ a) ∧
        ∀ (F : Axes) (h : a.2.2.2.1^2+a.2.2.2.2^2=1), a.2.1=F.p → a.2.2.1=F.b →
          (∀ z∈closedBall 0 r, u (a,z)=T a.1 (F.rotation.trans S) h z) ∧
          IsMinOn (T a.1 (F.rotation.trans S) h) (closedBall 0 r) (φ a) := by
  let a₀ : SliceParameters A := sliceCenter c₀ s₀
  obtain ⟨φ,R,hR,hφ,hsm,hm⟩ := smooth_normal_minimum hu a₀ hstrict hH
  obtain ⟨V,hV,B,hB,hVB⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨r,hr,hBr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hB (closedBall_mem_nhds (0:Normal) hR))
  have hin : ∀ᶠ a in 𝓝 a₀, φ a∈ball 0 r := hsm.continuousAt (by rw [hφ]; exact ball_mem_nhds 0 hr)
  refine ⟨φ,r,hr,hφ,hsm,?_⟩
  filter_upwards [hm,hin,hV] with a hmin hφa ha
  have hmr : IsMinOn (fun z => u (a,z)) (closedBall 0 r) (φ a) := fun z hz => hmin.2 (hBr hz).2
  refine ⟨hφa,hmr,?_⟩
  intro F h hFp hFb
  have eqs (z) (hz : z∈closedBall 0 r) : u (a,z)=T a.1 (F.rotation.trans S) h z :=
    hVB (Set.mk_mem_prod ha (hBr hz).1) F h hFp hFb
  refine ⟨eqs,?_⟩
  intro z hz
  exact (eqs (φ a) (ball_subset_closedBall hφa)).symm.le.trans ((hmr hz).trans (eqs z hz).le)

/-- At every longitude and every choice of axes, the actual deformed
curvature numerator has a moving minimum on a fixed normal ball. The
minimizing graph is jointly smooth in all metric parameters, the Cartesian
axes, and the relative phase. Valid axes and phases give intrinsic minima. -/
theorem moving_slice_minimum {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    {g : A → TotalMetric} (hg : ChartsRegular g) {t : ℝ} (ht : 0<t)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (S : Orthogonal) {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1) :
    ∃ (u : SliceParameters A × Normal → ℝ) (φ : SliceParameters A → Normal) (r : ℝ),
      ContDiff ℝ ∞ u ∧ 0<r ∧ φ (sliceCenter c₀ s₀)=0 ∧ ContDiffAt ℝ ∞ φ (sliceCenter c₀ s₀) ∧
      ∀ᶠ a in 𝓝 (sliceCenter c₀ s₀), φ a∈ball 0 r ∧
        IsMinOn (fun z => u (a,z)) (closedBall 0 r) (φ a) ∧
        ∀ (F : Axes) (h : a.2.2.2.1^2+a.2.2.2.2^2=1), a.2.1=F.p → a.2.2.1=F.b →
          (∀ z∈closedBall 0 r, u (a,z)=sliceNumerator ht (g a.1) (F.rotation.trans S) h z) ∧
          IsMinOn (sliceNumerator ht (g a.1) (F.rotation.trans S) h) (closedBall 0 r) (φ a) := by
  let a₀ : SliceParameters A := sliceCenter c₀ s₀
  obtain ⟨u,hu,he⟩ := slice_field hg ht S h₀
  have htend : Tendsto (fun z : Normal => (a₀,z)) (𝓝 0) (𝓝 (a₀,0)) := (continuous_const.prodMk continuous_id).tendsto _
  have hslice : (fun z => u (a₀,z)) =ᶠ[𝓝 0] intrinsicTimeSlice ht h₀ := by
    filter_upwards [htend.eventually he] with z hz
    exact (hz originAxes h₀ rfl rfl).trans (slice_background ht hbg _ h₀ z)
  have hH : (normalHessian u (a₀,0)).IsInvertible := by
    rw [normalHessian_eq_slice hu,(hslice.fderiv (𝕜:=ℝ)).fderiv_eq]
    exact intrinsicTimeSlice_hessian_invertible ht h₀
  have hstrict : ∀ᶠ z in 𝓝 (0:Normal), z ≠ 0 → u (a₀,0)<u (a₀,z) := by
    filter_upwards [hslice,strict_near_zero ht h₀] with z hz hpos hn
    rw [show u (a₀,0)=0 from hslice.eq_of_nhds.trans (intrinsicTimeSlice_zero ht h₀),hz]
    exact hpos hn
  obtain ⟨φ,r,hr,hφ,hsm,hm⟩ := minimum_of_slice_field (fun v R {_ _} h => sliceNumerator ht (g v) R h) S u hu he hH hstrict
  exact ⟨u,φ,r,hu,hr,hφ,hsm,hm⟩

end Petersen.CompactPlanes
