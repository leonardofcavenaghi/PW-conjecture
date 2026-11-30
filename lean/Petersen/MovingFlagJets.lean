import Petersen.SectionalMinimumOverlap
import Petersen.PhaseExtension

/-! # Extension of intrinsic phase-independent jets to every nearby flag -/

noncomputable section
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice DiagonalAxes Filter Topology
open Real (cos sin)
open scoped ContDiff
variable {t : ℝ} {ht : 0<t} {g : ℝ → TotalMetric}
local notation "Frame₃" => Background.LatitudeSlice.Axes

private theorem timed_slice_jet (M : TimedMinimum (t:=fun _ : ℝ=>t) (fun _=>ht) g S c s)
    (n : ℕ) (θ : ℝ) : ContinuousAt (fun δ=>partialTime n M.value (0,centralFlag (cos δ) (sin δ))) θ := by
  have hC : Continuous (fun δ : ℝ=>((0,centralFlag (cos δ) (sin δ)) : SliceParameters ℝ)) := by dsimp [centralFlag]; fun_prop
  have h:=((M.jet_smooth n ((1:ℝ),0)).continuous.comp hC).continuousAt (x:=θ)
  have he (δ q : ℝ) : ((0,centralFlag (cos δ) (sin δ)) : SliceParameters ℝ)+q • ((1:ℝ),0)=(q,centralFlag (cos δ) (sin δ)) := by simp
  change ContinuousAt (fun δ=>iteratedDeriv n (fun q : ℝ=>M.value (((0,centralFlag (cos δ) (sin δ)):SliceParameters ℝ)+q • ((1:ℝ),0))) 0) θ at h
  simpa only [he,partialTime] using h

/-- Dense generic phases determine a phase-independent centered sectional
jet on the entire circle for every representative of the minimizing branch. -/
theorem centered_jet_of_generic (hg : ChartsRegular g)
    (hbg : ∀ p X Y,(g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (S : Orthogonal) (n : ℕ) (β : ℝ)
    (hG : ∀ (δ : ℝ),sin δ≠0 → ∀ M : SectionalMinimum ht g S (cos δ) (sin δ),
      partialTime n M.value (0,centralFlag (cos δ) (sin δ))=β)
    {c s : ℝ} (hcs : c^2+s^2=1) (M : SectionalMinimum ht g S c s) :
    partialTime n M.value (0,centralFlag c s)=β := by
  obtain ⟨θ,hc,hs⟩:=phase_of_unit c (-s) (by simpa only [neg_sq] using hcs)
  have hs' : sin θ=s := neg_injective hs
  subst c; subst s
  obtain ⟨K⟩:=timedMinimum_exists (t:=fun _ : ℝ=>t) (fun _=>ht) contDiff_const hg hbg S hcs
  have hC : Continuous (fun δ : ℝ=>((0:ℝ),cos δ,sin δ)) := by fun_prop
  have hrep := (hC.tendsto θ).eventually K.recenter_phase
  have hconst : ∃ᶠ δ in 𝓝 θ,partialTime n K.value (0,centralFlag (cos δ) (sin δ))=β := by
    apply ((generic_phase_frequent θ).and_eventually hrep).mono
    intro δ hδ
    obtain ⟨N,he⟩:=hδ.2 (Real.cos_sq_add_sin_sq _) hbg id contDiffAt_id rfl (Eventually.of_forall fun _=>rfl)
    have h:=hG δ hδ.1 N
    simpa only [partialTime,he,id_eq] using h
  have hj := tendsto_nhds_unique_of_frequently_eq ((timed_slice_jet K n θ).tendsto) (tendsto_const_nhds (x:=β)) hconst
  obtain ⟨N,he⟩:=hrep.self_of_nhds hcs hbg id contDiffAt_id rfl (Eventually.of_forall fun _=>rfl)
  have h:=M.jet_unique N hcs n
  simpa only [partialTime,he,id_eq] using h.trans (by simpa only [partialTime,he,id_eq] using hj)

/-- Each nearby valid flag inherits the physical centered jet with its
properly rotated unit normal. This also proves the required statement
on neighborhoods of diagonal and antidiagonal flags. -/
theorem nearby_jet_property (hg : ChartsRegular g)
    (hbg : ∀ p X Y,(g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (n : ℕ) (P : Vec → ℝ → Prop)
    (hC : ∀ (F : Frame₃) (c s : ℝ) (h : c^2+s^2=1) (N : SectionalMinimum ht g F.rotation c s),
      P F.b (partialTime n N.value (0,centralFlag c s)))
    (S : Frame₃) {c s : ℝ} (hcs : c^2+s^2=1) (M : SectionalMinimum ht g S.rotation c s) :
    ∀ᶠ k in 𝓝 (centralFlag c s),k∈validFlags → P (S.linear k.2.1) (partialTime n M.value (0,k)) := by
  obtain ⟨K⟩:=timedMinimum_exists (t:=fun _ : ℝ=>t) (fun _=>ht) contDiff_const hg hbg S.rotation hcs
  obtain ⟨N,he⟩:=K.recenter_phase.self_of_nhds hcs hbg id contDiffAt_id rfl (Eventually.of_forall fun _=>rfl)
  let i (k : SliceFlags) := ((0:ℝ),k)
  have hc : Continuous i := continuous_const.prodMk continuous_id
  have hto : Tendsto i (𝓝 (centralFlag c s)) (𝓝 (sliceCenter c s)) := hc.tendsto _
  filter_upwards [hto.eventually K.recenter_flags,hto.eventually (M.values_unique N).eventually_nhds] with k hk hEq hkV
  obtain ⟨F,hp,hb,hu⟩:=hkV
  obtain ⟨J,hJ⟩:=hk F hu hp.symm hb.symm hbg id contDiffAt_id rfl (Eventually.of_forall fun _=>rfl)
  have hq : (fun q=>M.value (q,k)) =ᶠ[𝓝 0] fun q=>N.value (q,k) :=
    ((continuous_id.prodMk (continuous_const (y:=k))).tendsto (0:ℝ)).eventually hEq |>.mono fun _ h=>h ⟨F,hp,hb,hu⟩
  let F' := composeAxes S F
  have hrot : F'.rotation=F.rotation.trans S.rotation := composeAxes_rotation S F
  have hj : P F'.b (partialTime n J.value (0,centralFlag k.2.2.1 k.2.2.2)) := by
    revert J; rw [←hrot]; intro J _; exact hC F' _ _ hu J
  have hflag : rotateFlags F (centralFlag k.2.2.1 k.2.2.2)=k := by
    change (F.linear ![1,0,0],F.linear ![0,0,1],k.2.2)=k
    rw [F.linear_p,F.linear_b,hp,hb]
  change P (S.linear k.2.1) (iteratedDeriv n (fun q=>M.value (q,k)) 0)
  rw [hq.iteratedDeriv_eq n]
  simp only [partialTime,hJ,id_eq,hflag] at hj
  rw [show S.linear k.2.1=F'.b from congrArg S.linear hb.symm]
  simpa only [he,id_eq] using hj

theorem nearby_jets_of_centered (hg : ChartsRegular g)
    (hbg : ∀ p X Y,(g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y)
    (n : ℕ) (β : Vec → ℝ)
    (hC : ∀ (F : Frame₃) (c s : ℝ) (h : c^2+s^2=1) (N : SectionalMinimum ht g F.rotation c s),
      partialTime n N.value (0,centralFlag c s)=β F.b)
    (S : Frame₃) {c s : ℝ} (hcs : c^2+s^2=1) (M : SectionalMinimum ht g S.rotation c s) :
    ∀ᶠ k in 𝓝 (centralFlag c s),k∈validFlags → partialTime n M.value (0,k)=β (S.linear k.2.1) :=
  nearby_jet_property hg hbg n (fun b v => v=β b) hC S hcs M

end Petersen.CompactPlanes
