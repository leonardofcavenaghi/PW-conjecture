import Petersen.LatitudeSectionalMinimum
import Petersen.LocalJetPositivity

/-! # Positive sectional curvature from the signs of the actual reduced coefficients -/

noncomputable section
open Filter Topology Set Matrix Metric
open scoped Matrix ContDiff
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice

abbrev SliceFlags := Vec × Vec × ℝ × ℝ

def centralFlag (c s : ℝ) : SliceFlags := (![1,0,0],north,c,s)

def validFlags : Set SliceFlags := {k | ∃ F : Axes, F.p=k.1 ∧ F.b=k.2.1 ∧ k.2.2.1^2+k.2.2.2^2=1}

/-- One actual local minimum, in an extension to the four unconstrained
Cartesian flag variables. Its value on the valid flags is sectional curvature. -/
structure SectionalMinimum {t : ℝ} (ht : 0<t) (g : ℝ → TotalMetric) (S : Orthogonal) (c s : ℝ) where
  value : ℝ × SliceFlags → ℝ
  optimizer : ℝ × SliceFlags → Normal
  radius : ℝ
  radius_pos : 0<radius
  optimizer_at_center : optimizer (0,centralFlag c s)=0
  value_smooth : ContDiffAt ℝ ∞ value (0,centralFlag c s)
  optimizer_smooth : ContDiffAt ℝ ∞ optimizer (0,centralFlag c s)
  realizes : ∀ᶠ a in 𝓝 ((0:ℝ),centralFlag c s), optimizer a∈ball 0 radius ∧
    ∀ (F : Axes) (h : a.2.2.2.1^2+a.2.2.2.2^2=1), a.2.1=F.p → a.2.2.1=F.b →
      value a=sliceSectional ht (g a.1) (F.rotation.trans S) h (optimizer a) ∧
      IsMinOn (sliceSectional ht (g a.1) (F.rotation.trans S) h) (closedBall 0 radius) (optimizer a)

def sectionalMinimum {t : ℝ} (ht : 0<t) {g : ℝ → TotalMetric} (hg : ChartsRegular g)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (S : Orthogonal) {c s : ℝ} (h : c^2+s^2=1) : SectionalMinimum ht g S c s := Classical.choice (by
  obtain ⟨u,φ,r,hu,hr,hφ,hsm,hm⟩ := moving_sectional_minimum hg ht hbg S h
  refine ⟨⟨fun a => u (a,φ a),φ,r,hr,hφ,hu.contDiffAt.comp _ (contDiffAt_id.prodMk hsm),hsm,?_⟩⟩
  filter_upwards [hm] with a ha
  refine ⟨ha.1,?_⟩
  intro F h hFp hFb
  obtain ⟨hv,hmin⟩ := ha.2.2 F h hFp hFb
  exact ⟨hv _ (ball_subset_closedBall ha.1),hmin⟩)

/-- Every valid nearby flag has exactly zero reduced curvature at time zero. -/
theorem SectionalMinimum.background_zero {t : ℝ} {ht : 0<t} {g : ℝ → TotalMetric} {S : Orthogonal}
    {c s : ℝ} (M : SectionalMinimum ht g S c s)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) :
    ∀ᶠ k in 𝓝 (centralFlag c s), k∈validFlags → M.value (0,k)=0 := by
  have htend : Tendsto (fun k : SliceFlags => ((0:ℝ),k)) (𝓝 (centralFlag c s)) (𝓝 (0,centralFlag c s)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [htend.eventually M.realizes] with k hk ⟨F,hFp,hFb,h⟩
  obtain ⟨hv,hm⟩ := hk.2 F h hFp.symm hFb.symm
  have he (z : Normal) : sliceSectional ht (g 0) (F.rotation.trans S) h z =
      intrinsicTimeSlice ht h z / areaSq (Cheeger.totalMetric ht) (timePlane ht h z) :=
    sectional_background ht hbg _ h z
  have hzero : sliceSectional ht (g 0) (F.rotation.trans S) h 0=0 := by rw [he,intrinsicTimeSlice_zero,zero_div]
  apply le_antisymm
  · exact hv.le.trans ((hm (mem_closedBall_self M.radius_pos.le)).trans hzero.le)
  · rw [hv,he]; exact div_nonneg (BackgroundTime.intrinsic_nonneg ht _ _ _) (areaSq_pos _ _).le

/-- The final intrinsic positivity implication for the full deformed family.
The hypotheses involve only the first three time derivatives of its actual
local minimum. They include no uniform remainder, chart-coverage or moving
minimum assumptions. The sign of the third derivative is required at a
central flag only when its second derivative vanishes there. -/
theorem positive_of_sectional_jets_hemisphere {t : ℝ} (ht : 0<t) {g : ℝ → TotalMetric} (hg : ChartsRegular g)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hjets : ∀ (S : Axes),0≤S.b ⬝ᵥ north → ∀ (c s : ℝ) (h : c^2+s^2=1),
      let m := (sectionalMinimum ht hg hbg S.rotation h).value
      (∀ᶠ k in 𝓝 (centralFlag c s), k∈validFlags → partialTime 1 m (0,k)=0 ∧ 0≤partialTime 2 m (0,k)) ∧
      (partialTime 2 m (0,centralFlag c s)=0 → 0<partialTime 3 m (0,centralFlag c s))) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), PositiveSectionalCurvature (g q) := by
  apply eventually_positive_of_flat_germs ht g (numerator_congr ht hbg) (fun _ _ => (numerator_joint ht hg).continuousAt)
  apply flat_germs_of_slice_germs_hemisphere
  intro S hn c s h
  let M := sectionalMinimum ht hg hbg S.rotation h
  obtain ⟨h₁₂,h₃⟩ := hjets S hn c s h
  have hvalid : centralFlag c s∈validFlags := ⟨originAxes,rfl,rfl,h⟩
  obtain ⟨B,hB,hpos⟩ := local_positive_of_reduced_jets (m:=M.value) hvalid (M.value_smooth.of_le (by decide))
    (by
      filter_upwards [M.background_zero hbg,h₁₂] with k hk hj hv
      exact ⟨hk hv,hj hv⟩) h₃
  obtain ⟨I,hI,J,hJ,hIJ⟩ := mem_nhds_prod_iff.mp M.realizes
  let π := fun w : Vec × Vec × ℝ × ℝ × Normal => (w.1,w.2.1,w.2.2.1,w.2.2.2.1)
  let ν := fun w : Vec × Vec × ℝ × ℝ × Normal => w.2.2.2.2
  have hπ : Continuous π := by dsimp [π]; fun_prop
  have hν : Continuous ν := by dsimp [ν]; fun_prop
  let W := (π ⁻¹' (B∩J)) ∩ (ν ⁻¹' ball 0 M.radius)
  have hW : W∈𝓝 (![1,0,0],north,c,s,0) := inter_mem (hπ.continuousAt (inter_mem hB hJ))
    (hν.continuousAt (ball_mem_nhds _ M.radius_pos))
  refine ⟨W,hW,?_⟩
  filter_upwards [hI,hpos] with q hq hpq hqp F C T hCT z hz
  let k : SliceFlags := (F.p,F.b,C,T)
  have hkB : k∈B := hz.1.1
  have hkJ : k∈J := hz.1.2
  have hzB : z∈ball 0 M.radius := hz.2
  have hp := hpq hqp k hkB ⟨F,rfl,rfl,hCT⟩
  have hh := hIJ (mk_mem_prod hq hkJ)
  obtain ⟨he,hmin⟩ := hh.2 F hCT rfl rfl
  have hsec := hp.trans_le (he.le.trans (hmin (ball_subset_closedBall hzB)))
  change 0<sliceNumerator ht (g q) (F.rotation.trans S.rotation) hCT z / areaSq (g q) (rotatedPlane ht (F.rotation.trans S.rotation) hCT z) at hsec
  exact (div_pos_iff_of_pos_right (areaSq_pos _ _)).mp hsec

theorem positive_of_sectional_jets_oriented {t : ℝ} (ht : 0<t) {g : ℝ → TotalMetric} (hg : ChartsRegular g)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hjets : ∀ (S : Axes) (c s : ℝ) (h : c^2+s^2=1),
      let m := (sectionalMinimum ht hg hbg S.rotation h).value
      (∀ᶠ k in 𝓝 (centralFlag c s), k∈validFlags → partialTime 1 m (0,k)=0 ∧ 0≤partialTime 2 m (0,k)) ∧
      (partialTime 2 m (0,centralFlag c s)=0 → 0<partialTime 3 m (0,centralFlag c s))) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), PositiveSectionalCurvature (g q) := by
  exact positive_of_sectional_jets_hemisphere ht hg hbg (fun F _=>hjets F)

theorem positive_of_sectional_jets {t : ℝ} (ht : 0<t) {g : ℝ → TotalMetric} (hg : ChartsRegular g)
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (hjets : ∀ (S : Orthogonal) (c s : ℝ) (h : c^2+s^2=1),
      let m := (sectionalMinimum ht hg hbg S h).value
      (∀ᶠ k in 𝓝 (centralFlag c s), k∈validFlags → partialTime 1 m (0,k)=0 ∧ 0≤partialTime 2 m (0,k)) ∧
      (partialTime 2 m (0,centralFlag c s)=0 → 0<partialTime 3 m (0,centralFlag c s))) :
    ∀ᶠ q in 𝓝[>] (0:ℝ), PositiveSectionalCurvature (g q) := by
  exact positive_of_sectional_jets_oriented ht hg hbg (fun F=>hjets F.rotation)

end Petersen.CompactPlanes
