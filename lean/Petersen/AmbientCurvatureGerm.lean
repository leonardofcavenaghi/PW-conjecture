import Petersen.CompactFamilyCurvature

/-! # A smooth ambient representative for the curvature of a family of metrics -/

noncomputable section
open Filter Set Topology Manifold Metric
open scoped ContDiff
namespace Petersen.CompactPlanes
open SphereChart GaugeComparison RotationExpansion

local instance : Fact (Module.finrank ℝ Cheeger.E₃ = 2+1) := ⟨by simp⟩

private def chartVec (p : Sphere₂) (v : Background.Vec) : E₂ :=
  let a := Cheeger.coords.symm v
  (orthCoords p) ((2/(1-inner ℝ (-p.val) a)) • (Orth (-p)).orthogonalProjection a)

private theorem chartVec_on_sphere (p u : Sphere₂) : chartVec p (Cheeger.point u)=extChartAt (𝓡 2) p u := by
  change (orthCoords p) ((2/(1-inner ℝ (-p.val) (Cheeger.coords.symm (Cheeger.coords u.val)))) •
    (Orth (-p)).orthogonalProjection (Cheeger.coords.symm (Cheeger.coords u.val))) = _
  rw [Cheeger.coords.symm_apply_apply]
  rfl

private theorem chartVec_regular (p : Sphere₂) : ∀ᶠ v in 𝓝 (Cheeger.point p), ContDiffAt ℝ ∞ (chartVec p) v := by
  let δ := fun v : Background.Vec => 1-inner ℝ (-p.val) (Cheeger.coords.symm v)
  have hδ : ContDiff ℝ ∞ δ := contDiff_const.sub (contDiff_const.inner ℝ Cheeger.coords.symm.toContinuousLinearMap.contDiff)
  have hδ₀ : δ (Cheeger.point p) ≠ 0 := by simp [δ,Cheeger.point]
  filter_upwards [hδ.continuous.continuousAt.eventually_ne hδ₀] with v hv
  apply (orthCoords p).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp v
  exact (contDiffAt_const.div hδ.contDiffAt hv).smul
    ((Orth (-p)).orthogonalProjection.contDiff.comp Cheeger.coords.symm.toContinuousLinearMap.contDiff).contDiffAt

private theorem ambient_isEmbedding : IsEmbedding Cheeger.ambientPoint := by
  have he : IsEmbedding Cheeger.point := Cheeger.coords.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  exact he.prodMap he

private theorem chart_target (p : Petersen.Total) : (extChartAt totalModel p).target = univ := by
  have h (s : Sphere₂) : (extChartAt (𝓡 2) s).target = univ := by
    rw [extChartAt_target]
    have he : (chartAt E₂ s).target=univ := stereographic'_target (-s)
    simp [he]
  rw [extChartAt_prod,PartialEquiv.prod_target,h,h,univ_prod_univ]

/-- On an ambient neighborhood of each sphere pair, the genuine curvature
of a smooth metric family has a globally smooth representative in the time,
point, and two ambient tangent vectors. -/
theorem ambient_germs {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : A → TotalMetric}
    (hg : ∀ r : E₄ → Petersen.Total, ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r →
      ∃ G : A × E₄ → Form, ContDiff ℝ ∞ G ∧ ∀ q, parameterSlice G q = paramTensor (g q) r)
    (p₀ : Petersen.Total) :
    ∃ (K B : A × Background.Total × Background.Total × Background.Total → ℝ)
      (U : Set Background.Total), ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ B ∧ U ∈ 𝓝 (Cheeger.ambientPoint p₀) ∧
      ∀ (p : Petersen.Total), Cheeger.ambientPoint p∈U → ∀ (q : A) (X Y : E₄),
        K (q,Cheeger.ambientPoint p,Cheeger.ambientD p X,Cheeger.ambientD p Y)=curvatureNumerator (g q) p X Y ∧
        B (q,Cheeger.ambientPoint p,Cheeger.ambientD p X,Cheeger.ambientD p Y)=(g q).inner p X Y := by
  let e := extChartAt totalModel p₀
  let χ := fun w : Background.Total => (chartVec p₀.1 w.1,chartVec p₀.2 w.2)
  have hχ (p : Petersen.Total) : χ (Cheeger.ambientPoint p)=e p :=
    Prod.ext (chartVec_on_sphere _ _) (chartVec_on_sphere _ _)
  have hreg : ∀ᶠ w in 𝓝 (Cheeger.ambientPoint p₀), ContDiffAt ℝ ∞ χ w := by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually (chartVec_regular p₀.1),
      continuous_snd.continuousAt.tendsto.eventually (chartVec_regular p₀.2)] with w h₁ h₂
    exact (h₁.comp w contDiffAt_fst).prodMk (h₂.comp w contDiffAt_snd)
  obtain ⟨C,hC,hCe⟩ := smooth_extension χ (Cheeger.ambientPoint p₀) hreg
  obtain ⟨O,hOC,hO,hpO⟩ := _root_.mem_nhds_iff.mp hCe
  have hsrc := extChartAt_source_mem_nhds (I:=totalModel) p₀
  rw [ambient_isEmbedding.isInducing.nhds_eq_comap,Filter.mem_comap] at hsrc
  obtain ⟨U,hU,hsrc⟩ := hsrc
  let r := e.symm
  have hr := inverseChart_smooth p₀
  let P := Cheeger.ambientPoint ∘ r
  have hP : ContDiff ℝ ∞ P := contMDiff_iff_contDiff.mp (Cheeger.ambientPoint_smooth.comp hr)
  let J (x : E₄) : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel r x
  have hJ (x : E₄) : (J x).IsInvertible := by
    have htar : x∈e.target := (chart_target p₀) ▸ Set.mem_univ x
    have H := isInvertible_mfderivWithin_extChartAt_symm (I:=totalModel) htar
    have hrange : Set.range totalModel=univ := by rw [ModelWithCorners.range_prod]; simp
    rwa [hrange,mfderivWithin_univ] at H
  have hD (x v : E₄) : fderiv ℝ P x v=Cheeger.ambientD (r x) (J x v) := by
    have he := mfderiv_comp x (Cheeger.ambientPoint_smooth.mdifferentiable (by simp) _)
      (hr.mdifferentiable (by simp) x)
    rw [mfderiv_eq_fderiv,Cheeger.ambientD_eq] at he
    exact congrArg (fun D : E₄ →L[ℝ] Background.Total => D v) he
  obtain ⟨G,hG,hGe⟩ := hg r hr
  let L := fun v : A × E₄ × E₄ × E₄ => coordinateCurvature (parameterSlice G v.1) v.2.1 v.2.2.1 v.2.2.2
  have hL : ContDiff ℝ ∞ L := by
    apply contDiff_iff_contDiffAt.mpr
    intro v
    apply curvature_parameters hG contDiff_fst contDiff_snd.fst contDiff_snd.snd.fst contDiff_snd.snd.snd
    have hG₀ (a b : E₄) : G (v.1,v.2.1) a b=(g v.1).inner (r v.2.1) (J v.2.1 a) (J v.2.1 b) :=
      congrArg (fun T : ChartTensor => T v.2.1 a b) (hGe v.1)
    apply IsUnit.ne_zero
    apply field_matrix_regular (fun x => G (v.1,x)) v.2.1
    · intro a b; rw [hG₀,hG₀,(g v.1).symm]
    · intro a ha; rw [hG₀]; apply (g v.1).pos
      obtain ⟨D,hD⟩ := hJ v.2.1
      rw [←hD]
      exact D.map_ne_zero_iff.mpr ha
  let Φ := fun v : A × Background.Total × Background.Total × Background.Total =>
    (v.1,C v.2.1,fderiv ℝ C v.2.1 v.2.2.1,fderiv ℝ C v.2.1 v.2.2.2)
  have hDC : ContDiff ℝ ∞ (fun v : A × Background.Total × Background.Total × Background.Total => fderiv ℝ C v.2.1) := (hC.fderiv_right (m:=∞) (by simp)).comp contDiff_snd.fst
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk ((hC.comp contDiff_snd.fst).prodMk
    ((hDC.clm_apply contDiff_snd.snd.fst).prodMk (hDC.clm_apply contDiff_snd.snd.snd)))
  let B := fun v : A × E₄ × E₄ × E₄ => G (v.1,v.2.1) v.2.2.1 v.2.2.2
  have hB : ContDiff ℝ ∞ B := ((hG.comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_apply contDiff_snd.snd.fst).clm_apply contDiff_snd.snd.snd
  refine ⟨L ∘ Φ,B ∘ Φ,O ∩ U,hL.comp hΦ,hB.comp hΦ,
    inter_mem (hO.mem_nhds hpO) hU,?_⟩
  intro p hp q X Y
  have hp₁ : p ∈ e.source := hsrc hp.2
  let x := e p
  have hx : r x=p := e.left_inv hp₁
  have hval : C (Cheeger.ambientPoint p)=x := (hOC hp.1).trans (hχ p)
  have hP₀ : P x=Cheeger.ambientPoint p := congrArg Cheeger.ambientPoint hx
  have hid : C ∘ P =ᶠ[𝓝 x] id := by
    filter_upwards [hP.continuous.continuousAt.tendsto.eventually (hO.mem_nhds (hP₀ ▸ hp.1))] with y hy
    change C (P y)=y
    exact (hOC hy).trans ((hχ (r y)).trans (e.right_inv ((chart_target p₀) ▸ Set.mem_univ y)))
  have hi := hid.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (hC.differentiable (by simp) _) (hP.differentiable (by simp) _),fderiv_id] at hi
  have hj (V : E₄) : J x (fderiv ℝ C (Cheeger.ambientPoint p) (Cheeger.ambientD p V)) = V := by
    obtain ⟨D,hDe⟩ := hJ x
    obtain ⟨w,hw⟩ := D.surjective V
    change D.toContinuousLinearMap w=V at hw
    rw [hDe] at hw
    have H := congrArg (fun T : E₄ →L[ℝ] E₄ => T w) hi
    change fderiv ℝ C (P x) (fderiv ℝ P x w)=w at H
    rw [hP₀,hD,hw,hx] at H
    rw [H,hw]
  constructor
  · change coordinateCurvature (parameterSlice G q) (C (Cheeger.ambientPoint p)) _ _ = _
    rw [hval,hGe,intrinsic_in_param _ hr _ (hJ x)]
    change curvatureNumerator (g q) (r x) (J x _) (J x _)=_
    rw [hj,hj,hx]
  · change parameterSlice G q (C (Cheeger.ambientPoint p)) _ _ = _
    rw [hval,hGe]
    change (g q).inner (r x) (J x _) (J x _)=_
    rw [hj,hj,hx]

theorem ambient_germ {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {g : A → TotalMetric}
    (hg : ∀ r : E₄ → Petersen.Total, ContMDiff 𝓘(ℝ,E₄) totalModel ∞ r →
      ∃ G : A × E₄ → Form, ContDiff ℝ ∞ G ∧ ∀ q, parameterSlice G q = paramTensor (g q) r)
    (p₀ : Petersen.Total) :
    ∃ (K : A × Background.Total × Background.Total × Background.Total → ℝ)
      (U : Set Background.Total), ContDiff ℝ ∞ K ∧ U ∈ 𝓝 (Cheeger.ambientPoint p₀) ∧
      ∀ (p : Petersen.Total), Cheeger.ambientPoint p∈U → ∀ (q : A) (X Y : E₄),
        K (q,Cheeger.ambientPoint p,Cheeger.ambientD p X,Cheeger.ambientD p Y)=curvatureNumerator (g q) p X Y := by
  obtain ⟨K,_,U,hK,_,hU,he⟩ := ambient_germs hg p₀
  exact ⟨K,U,hK,hU,fun p hp q X Y => (he p hp q X Y).1⟩

end Petersen.CompactPlanes
