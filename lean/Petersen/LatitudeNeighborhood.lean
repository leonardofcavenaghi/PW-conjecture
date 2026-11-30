import Petersen.LatitudeFrame
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Actual coverage of nearby planes by the latitude graph -/

noncomputable section
open Matrix Filter Topology Submodule
open scoped Matrix ContDiff
namespace Petersen.Background.LatitudeSlice

def unitVec (x : Vec) : Vec := (Real.sqrt (lengthSq x))⁻¹ • x

private theorem unitVec_length {x : Vec} (hx : 0 < lengthSq x) : lengthSq (unitVec x) = 1 := by
  have hs := (Real.sqrt_pos.mpr hx).ne'
  have h := Real.sq_sqrt hx.le
  change (Real.sqrt (lengthSq x))⁻¹ • x ⬝ᵥ ((Real.sqrt (lengthSq x))⁻¹ • x) = 1
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  change _ * (_ * lengthSq x) = 1
  field_simp
  nlinarith only [h]

private theorem lengthSq_smooth : ContDiff ℝ ∞ lengthSq := by
  change ContDiff ℝ ∞ (fun x : Vec => x ⬝ᵥ x)
  simp only [dotProduct,Fin.sum_univ_three]
  fun_prop

private theorem unitVec_smooth {x : Vec} (hx : lengthSq x ≠ 0) : ContDiffAt ℝ ∞ unitVec x :=
  ((lengthSq_smooth.contDiffAt.sqrt hx).inv (Real.sqrt_ne_zero'.mpr
    (lt_of_le_of_ne (lengthSq_nonneg _) hx.symm))).smul contDiffAt_id

private theorem trial_smooth :
    ContDiff ℝ ∞ (fun q : FrameData × ℝ => trialAxis q.1.1 q.2) := by
  simp only [trialAxis,dotProduct,Fin.sum_univ_three]
  fun_prop

private theorem cross_smooth : ContDiff ℝ ∞ (fun x : Vec × Vec => x.1 ⨯₃ x.2) :=
  ((crossProduct : Vec →ₗ[ℝ] Vec →ₗ[ℝ] Vec).toContinuousBilinearMap.contDiff.comp contDiff_fst).clm_apply contDiff_snd

private theorem gauge_smul (f : FrameData) (b : Vec) (r : ℝ) :
    gaugeResidual f (r • b) = r^2 * gaugeResidual f b := by
  simp [gaugeResidual,map_smul,LinearMap.smul_apply,dotProduct_smul,smul_dotProduct]
  ring

private theorem det_continuous :
    Continuous (fun q : FrameData × Vec × Vec => longitudinalDet q.1 q.2.1 q.2.2) := by
  unfold longitudinalDet
  simp only [dotProduct,Fin.sum_univ_three]
  fun_prop

set_option maxHeartbeats 3600000 in
/-- Every tangent frame sufficiently close to a given flat frame admits
the graph on which the intrinsic curvature estimate was proved. The chosen
axis varies smoothly through the diagonal and antidiagonal. -/
theorem nearby_normal_graph_smooth {c s : ℝ} (h : c^2+s^2=1) :
    ∃ b : FrameData → Vec, (∀ᶠ f in 𝓝 (centerFrame c s), ContDiffAt ℝ ∞ b f) ∧ b (centerFrame c s) = north ∧
      ∀ᶠ f in 𝓝 (centerFrame c s), lengthSq f.1.1 = 1 → lengthSq f.1.2 = 1 →
      tangent f.1 f.2.1 → tangent f.1 f.2.2 →
      let a₁ := b f ⨯₃ f.1.1
      let a₂ := unitVec (b f ⨯₃ f.1.2)
      let n₂ := f.1.2 ⨯₃ a₂
      lengthSq (b f) = 1 ∧ f.1.1 ⬝ᵥ b f = 0 ∧ lengthSq a₂ = 1 ∧
        let j := graphSlopes f (b f) a₂
        span ℝ {f.2.1,f.2.2} = span ℝ {(a₁,j 1 • n₂),(j 0 • b f,a₂+j 2 • n₂)} := by
  let a := centerFrame c s
  obtain ⟨θ,hθ₀,hθnear,he,hper⟩ := nearby_axis_smooth h
  have hθ := hθnear.self_of_nhds
  let B := fun f => trialAxis f.1 (θ f)
  have hB : ContDiffAt ℝ ∞ B a := trial_smooth.contDiffAt.comp a (contDiffAt_id.prodMk hθ)
  have hB₀ : B a = north := by
    change trialAxis (centerFrame c s).1 (θ (centerFrame c s)) = north
    rw [hθ₀]
    simp [trialAxis,centerFrame,point,north]
  have hn : lengthSq north = 1 := by norm_num [north,lengthSq]
  have hlen : 0 < lengthSq (B a) := by rw [hB₀,hn]; norm_num
  let b := unitVec ∘ B
  have hb : ContDiffAt ℝ ∞ b a := (unitVec_smooth hlen.ne').comp a hB
  have hb₀ : b a = north := by simp [b,hB₀,unitVec,hn]
  let A := fun f : FrameData => b f ⨯₃ f.1.2
  have hA : ContDiffAt ℝ ∞ A a := cross_smooth.contDiffAt.comp a (hb.prodMk contDiffAt_fst.snd)
  have hA₀ : A a = ![-s,c,0] := by
    change b a ⨯₃ (centerFrame c s).1.2 = _
    rw [hb₀]
    ext i; fin_cases i <;> simp [centerFrame,point,north,crossProduct]
  have haUnit : lengthSq (A a) = 1 := by rw [hA₀]; simp [lengthSq]; nlinarith only [h]
  let a₂ := unitVec ∘ A
  have h₂ : ContDiffAt ℝ ∞ a₂ a := (unitVec_smooth (by rw [haUnit]; norm_num)).comp a hA
  have h₂₀ : a₂ a = ![-s,c,0] := by
    change _⁻¹ • A a = _
    rw [haUnit,Real.sqrt_one,inv_one,one_smul,hA₀]
  let a₁ := fun f : FrameData => b f ⨯₃ f.1.1
  have h₁ : ContDiffAt ℝ ∞ a₁ a := cross_smooth.contDiffAt.comp a (hb.prodMk contDiffAt_fst.fst)
  have h₁₀ : a₁ a = ![0,1,0] := by
    change b a ⨯₃ (centerFrame c s).1.1 = _
    rw [hb₀]
    ext i; fin_cases i <;> simp [centerFrame,point,north,crossProduct]
  have hd : ContinuousAt (fun f => longitudinalDet f (a₁ f) (a₂ f)) a :=
    det_continuous.continuousAt.comp (continuousAt_id.prodMk (h₁.continuousAt.prodMk h₂.continuousAt))
  have hd₀ : longitudinalDet a (a₁ a) (a₂ a) = 1 := by
    rw [h₁₀,h₂₀]
    simp [a,centerFrame,point,first,second,longitudinalDet]
    nlinarith only [h]
  have hdne : longitudinalDet a (a₁ a) (a₂ a) ≠ 0 := hd₀.trans_ne one_ne_zero
  have hposB : ∀ᶠ f in 𝓝 a, 0 < lengthSq (B f) :=
    (lengthSq_smooth.continuous.continuousAt.comp hB.continuousAt) (lt_mem_nhds hlen)
  have hbs : ∀ᶠ f in 𝓝 a, ContDiffAt ℝ ∞ b f := by
    filter_upwards [hθnear,hposB] with f hθf hp
    exact (unitVec_smooth hp.ne').comp f (trial_smooth.contDiffAt.comp f (contDiffAt_id.prodMk hθf))
  refine ⟨b,hbs,hb₀,?_⟩
  have hposA : ∀ᶠ f in 𝓝 a, 0 < lengthSq (A f) :=
    (lengthSq_smooth.continuous.continuousAt.comp hA.continuousAt)
      (lt_mem_nhds (show 0 < lengthSq (A a) by rw [haUnit]; norm_num))
  filter_upwards [he,hposB,hposA,hd.eventually_ne hdne] with f hf hBf hAf hdF
  intro hp hq hx hy
  have hbu : lengthSq (b f) = 1 := unitVec_length hBf
  have hbp : f.1.1 ⬝ᵥ b f = 0 := by
    change f.1.1 ⬝ᵥ (_ • B f) = 0
    rw [dotProduct_smul,dotProduct_comm f.1.1 (B f),show B f ⬝ᵥ f.1.1 = 0 from hper f hp,smul_zero]
  have heu : gaugeResidual f (b f) = 0 := by
    change gaugeResidual f (_ • B f) = 0
    rw [gauge_smul,show gaugeResidual f (B f) = 0 from hf,mul_zero]
  have hu : lengthSq (a₂ f) = 1 := unitVec_length hAf
  exact ⟨hbu,hbp,hu,graph_frame_explicit hp hq hbu hbp hx hy heu hu hdF⟩

theorem nearby_normal_graph_explicit {c s : ℝ} (h : c^2+s^2=1) :
    ∃ b : FrameData → Vec, ContDiffAt ℝ ∞ b (centerFrame c s) ∧ b (centerFrame c s) = north ∧
      ∀ᶠ f in 𝓝 (centerFrame c s), lengthSq f.1.1 = 1 → lengthSq f.1.2 = 1 →
      tangent f.1 f.2.1 → tangent f.1 f.2.2 →
      let a₁ := b f ⨯₃ f.1.1
      let a₂ := unitVec (b f ⨯₃ f.1.2)
      let n₂ := f.1.2 ⨯₃ a₂
      lengthSq (b f) = 1 ∧ f.1.1 ⬝ᵥ b f = 0 ∧ lengthSq a₂ = 1 ∧
        let j := graphSlopes f (b f) a₂
        span ℝ {f.2.1,f.2.2} = span ℝ {(a₁,j 1 • n₂),(j 0 • b f,a₂+j 2 • n₂)} := by
  obtain ⟨b,hb,h₀,he⟩ := nearby_normal_graph_smooth h
  exact ⟨b,hb.self_of_nhds,h₀,he⟩

set_option maxHeartbeats 3600000 in
/-- Every tangent frame sufficiently close to a given flat frame admits
the graph on which the intrinsic curvature estimate was proved. The chosen
axis varies smoothly through the diagonal and antidiagonal. -/
theorem nearby_normal_graph {c s : ℝ} (h : c^2+s^2=1) :
    ∃ b : FrameData → Vec, ContDiffAt ℝ ∞ b (centerFrame c s) ∧ b (centerFrame c s) = north ∧
      ∀ᶠ f in 𝓝 (centerFrame c s), lengthSq f.1.1 = 1 → lengthSq f.1.2 = 1 →
      tangent f.1 f.2.1 → tangent f.1 f.2.2 →
      let a₁ := b f ⨯₃ f.1.1
      let a₂ := unitVec (b f ⨯₃ f.1.2)
      let n₂ := f.1.2 ⨯₃ a₂
      lengthSq (b f) = 1 ∧ f.1.1 ⬝ᵥ b f = 0 ∧ lengthSq a₂ = 1 ∧
        ∃ u v w : ℝ, span ℝ {f.2.1,f.2.2} = span ℝ {(a₁,v • n₂),(u • b f,a₂+w • n₂)} := by
  obtain ⟨b,hb,h₀,he⟩ := nearby_normal_graph_explicit h
  refine ⟨b,hb,h₀,?_⟩
  filter_upwards [he] with f hf hp hq hx hy
  obtain ⟨hB,hper,hA,hs⟩ := hf hp hq hx hy
  exact ⟨hB,hper,hA,_,_,_,hs⟩

end Petersen.Background.LatitudeSlice
