import Petersen.NearbySectionalMinimum

/-! # Recentring and uniqueness of reduced sectional values on overlapping slices -/

noncomputable section
open Filter Topology Set Metric Matrix
open scoped ContDiff Matrix
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily

/-- Any two local minimizing representatives agree on all nearby valid
flags, even when their optimization balls have different radii. -/
theorem SectionalMinimum.values_unique {t : ℝ} {ht : 0<t} {g : ℝ → TotalMetric} {S : Orthogonal} {c s : ℝ}
    (M N : SectionalMinimum ht g S c s) :
    ∀ᶠ a in 𝓝 ((0:ℝ),centralFlag c s), a.2∈validFlags → M.value a=N.value a := by
  have hM : ∀ᶠ a in 𝓝 ((0:ℝ),centralFlag c s), M.optimizer a∈closedBall 0 N.radius :=
    M.optimizer_smooth.continuousAt (by rw [M.optimizer_at_center]; exact closedBall_mem_nhds 0 N.radius_pos)
  have hN : ∀ᶠ a in 𝓝 ((0:ℝ),centralFlag c s), N.optimizer a∈closedBall 0 M.radius :=
    N.optimizer_smooth.continuousAt (by rw [N.optimizer_at_center]; exact closedBall_mem_nhds 0 M.radius_pos)
  filter_upwards [M.realizes,N.realizes,hM,hN] with a hm hn hM hN ⟨F,hp,hb,hc⟩
  obtain ⟨hval,hmin⟩ := hm.2 F hc hp.symm hb.symm
  obtain ⟨hval',hmin'⟩ := hn.2 F hc hp.symm hb.symm
  rw [hval,hval']
  exact le_antisymm (hmin hN) (hmin' hM)

theorem SectionalMinimum.jet_unique {t : ℝ} {ht : 0<t} {g : ℝ → TotalMetric} {S : Orthogonal} {c s : ℝ}
    (M N : SectionalMinimum ht g S c s) (hc : c^2+s^2=1) (n : ℕ) :
    partialTime n M.value (0,centralFlag c s)=partialTime n N.value (0,centralFlag c s) := by
  have hv : centralFlag c s∈validFlags := ⟨originAxes,rfl,rfl,hc⟩
  have hq : Tendsto (fun q : ℝ => (q,centralFlag c s)) (𝓝 0) (𝓝 (0,centralFlag c s)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have he : (fun q => M.value (q,centralFlag c s)) =ᶠ[𝓝 0] fun q => N.value (q,centralFlag c s) :=
    (hq.eventually (M.values_unique N)).mono (fun _ h => h hv)
  exact he.iteratedDeriv_eq n

/-- Composition of the two oriented orthonormal frames used to recenter
Cartesian flags at an arbitrary physical point of the flat locus. -/
def composeAxes (F G : Axes) : Axes :=
  ⟨F.linear G.p,F.linear G.b,(F.preserves_dot _ _).trans G.p_unit,
    (F.preserves_dot _ _).trans G.b_unit,(F.preserves_dot _ _).trans G.perp⟩

theorem composeAxes_rotation (F G : Axes) : (composeAxes F G).rotation=G.rotation.trans F.rotation := by
  have hlin (v : Vec) : (composeAxes F G).linear v=F.linear (G.linear v) := by
    change v 0 • F.linear G.p + v 1 • (F.linear G.b ⨯₃ F.linear G.p)+v 2 • F.linear G.b=_
    rw [←F.preserves_cross]
    simp only [Axes.linear,Axes.a,map_smul,map_add,LinearMap.coe_mk,AddHom.coe_mk]
  apply LinearIsometryEquiv.ext
  intro x
  apply Cheeger.coords.injective
  have eqn (H : Axes) (v : Cheeger.E₃) : Cheeger.coords (H.rotation v)=H.linear (Cheeger.coords v) := by
    have hh := H.ambient_rotation (Cheeger.coords v)
    change Cheeger.coords (H.rotation (Cheeger.coords.symm (Cheeger.coords v)))=_ at hh
    simpa only [Cheeger.coords.symm_apply_apply] using hh
  change Cheeger.coords ((composeAxes F G).rotation x)=Cheeger.coords (F.rotation (G.rotation x))
  rw [eqn,eqn,eqn,hlin]

def rotateFlags (F : Axes) (k : SliceFlags) : SliceFlags := (F.linear k.1,F.linear k.2.1,k.2.2)

private theorem rotateFlags_smooth (F : Axes) : ContDiff ℝ ∞ (rotateFlags F) := by
  let L := F.linear.toContinuousLinearMap
  change ContDiff ℝ ∞ (fun k : SliceFlags => (L k.1,L k.2.1,k.2.2))
  exact (L.contDiff.comp contDiff_fst).prodMk ((L.contDiff.comp contDiff_snd.fst).prodMk contDiff_snd.snd)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {t : A → ℝ} {ht : ∀ a,0<t a} {g : A → TotalMetric} {S : Orthogonal} {c s : ℝ}

/-- An arbitrary nearby valid choice of both moving axes and phase can be
used as the center of a new copy of the sectional reduction. Recentring
preserves the actual reduced value and keeps the common normal coordinates. -/
theorem TimedMinimum.recenter_flags (M : TimedMinimum ht g S c s) :
    ∀ᶠ y in 𝓝 (sliceCenter c s), ∀ (F : Axes) (h : y.2.2.2.1^2+y.2.2.2.2^2=1),
      y.2.1=F.p → y.2.2.1=F.b →
      (∀ p X Y, (g y.1).inner p X Y=(Cheeger.totalMetric (ht y.1)).inner p X Y) →
      ∀ (γ : ℝ → A), ContDiffAt ℝ ∞ γ 0 → γ 0=y.1 → (∀ᶠ q in 𝓝 0,t (γ q)=t y.1) →
      ∃ N : SectionalMinimum (ht y.1) (g ∘ γ) (F.rotation.trans S) y.2.2.2.1 y.2.2.2.2,
        ∀ q k, N.value (q,k)=M.value (γ q,rotateFlags F k) := by
  filter_upwards [M.realizes.eventually_nhds,M.background_optimizer] with y hy hopt F h hp hb hbg γ hγ hγ₀ hτ
  let B := fun a : ℝ × SliceFlags => (γ a.1,rotateFlags F a.2)
  let a₀ := ((0:ℝ),centralFlag y.2.2.2.1 y.2.2.2.2)
  have hB : ContDiffAt ℝ ∞ B a₀ := (hγ.comp a₀ contDiffAt_fst).prodMk ((rotateFlags_smooth F).contDiffAt.comp a₀ contDiffAt_snd)
  have hB₀ : B a₀=y := by
    change (γ 0,F.linear ![1,0,0],F.linear ![0,0,1],y.2.2.2)=y
    rw [hγ₀,F.linear_p,F.linear_b,←hp,←hb]
  have hBt : Tendsto B (𝓝 a₀) (𝓝 y) := hB₀ ▸ hB.continuousAt.tendsto
  have hv : y.2∈validFlags := ⟨F,hp.symm,hb.symm,h⟩
  refine ⟨⟨M.value ∘ B,M.optimizer ∘ B,M.radius,M.radius_pos,(congrArg M.optimizer hB₀).trans (hopt hv hbg),
    M.value_smooth.contDiffAt.comp a₀ hB,M.optimizer_smooth.contDiffAt.comp a₀ hB,?_⟩,fun _ _ => rfl⟩
  filter_upwards [hBt.eventually hy,continuous_fst.continuousAt.tendsto.eventually hτ] with a ha htime
  refine ⟨ha.1,fun G hc hp' hb' => ?_⟩
  obtain ⟨hv,hm⟩ := ha.2 (composeAxes F G) hc (congrArg F.linear hp') (congrArg F.linear hb')
  have hR : (composeAxes F G).rotation.trans S=G.rotation.trans (F.rotation.trans S) := by rw [composeAxes_rotation]; rfl
  have he : sliceSectional (ht (γ a.1)) (g (γ a.1)) ((composeAxes F G).rotation.trans S) hc=
      sliceSectional (ht y.1) (g (γ a.1)) (G.rotation.trans (F.rotation.trans S)) hc := by
    rw [hR]
    exact sliceSectional_same_time htime _ _ _ _ hc
  exact ⟨hv.trans (congrFun he _),he ▸ hm⟩

end Petersen.CompactPlanes
