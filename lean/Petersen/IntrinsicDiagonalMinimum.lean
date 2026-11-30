import Petersen.DiagonalGraphMinimum
import Petersen.IntrinsicDiagonalChart

/-! # Positive angular means for actual locally minimizing curvature numerators -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open BackgroundCurvature MetricFamily SphereChart Filter Topology Metric Real MeasureTheory Coefficients
open scoped ContDiff

def intrinsicDiagonalGraph (g : TotalMetric) (a : DiagonalAxis) {c s : ℝ} (hc : c^2+s^2=1) (v : Vec) : ℝ :=
  let R := a.axes.rotation
  let x := vector ![1,v 0,0,v 1]
  let y := vector ![0,v 2,1,v 3]
  4*curvatureNumerator g (totalMap R (center hc)) (rotatedChart R hc x) (rotatedChart R hc y)

def DiagonalRealizes (a : DiagonalAxis) (q : ℝ) (g : TotalMetric) : Prop :=
  ∃ b : BaseMetric, ProjectionSubmersion g b ∧
    ∀ p X Y, g.inner p X Y = assembled (t:=1) (by norm_num) a.amplitudes uncorrected q p X Y

theorem diagonal_realization (a : DiagonalAxis) :
    ∃ g : ℝ → TotalMetric, ∀ᶠ q in 𝓝 0,DiagonalRealizes a q (g q) := by
  classical
  let g (q : ℝ) := if hq : ∃ k,DiagonalRealizes a q k then hq.choose else Cheeger.totalMetric (t:=1) (by norm_num)
  have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  refine ⟨g,?_⟩
  filter_upwards [eventually_realized (t:=1) (by norm_num) a.amplitudes (f:=uncorrected) hf] with q hq
  obtain ⟨k,b,hp,hk,_⟩ := hq
  have h : ∃ k,DiagonalRealizes a q k := ⟨k,b,hp,hk⟩
  simpa only [g,dif_pos h] using h.choose_spec

theorem intrinsic_diagonal_minimum {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis)
    {g : ℝ → TotalMetric} (hg : ∀ᶠ q in 𝓝 0,DiagonalRealizes a q (g q)) :
    let hc : c^2+s^2=1 := by linarith only [h.cos_sq,h.sin_sq]
    ∃ (φ : ℝ → Vec) (r : ℝ), 0<r ∧ φ 0=0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
      (∀ᶠ q in 𝓝 0,φ q∈ball 0 r ∧ IsMinOn (intrinsicDiagonalGraph (g q) a hc) (closedBall 0 r) (φ q)) ∧
      deriv φ 0=(diagonalDisplacement a c s z).displacement ∧
      iteratedDeriv 2 (fun q=>intrinsicDiagonalGraph (g q) a hc (φ q)) 0/2=diagonalPhase a z := by
  dsimp only
  have hc : c^2+s^2=1 := by linarith [h.cos_sq,h.sin_sq]
  have he : ∀ᶠ q in 𝓝 0,∀ v, intrinsicDiagonalGraph (g q) a hc v=4*diagonalGraph a c s q v := by
    filter_upwards [hg] with q hq v
    obtain ⟨_,_,hk⟩ := hq
    exact congrArg (4*·) (intrinsic_diagonal h a q (g q) hk ![1,v 0,0,v 1] ![0,v 2,1,v 3])
  obtain ⟨φ,r,hr,hφ,hsm,hm,hd,h₂⟩ := diagonal_minimum h a
  have hj : (fun q=>intrinsicDiagonalGraph (g q) a hc (φ q)) =ᶠ[𝓝 0] fun q=>4*diagonalGraph a c s q (φ q) :=
    he.mono fun q hq=>hq _
  obtain ⟨u,hu,heu⟩ := diagonalGraph_extension h a
  have hs : ContDiffAt ℝ ∞ (fun q=>diagonalGraph a c s q (φ q)) 0 :=
    (hu.contDiffAt.comp 0 (contDiffAt_id.prodMk hsm)).congr_of_eventuallyEq (heu.mono fun q hq=>(hq _).symm)
  refine ⟨φ,r,hr,hφ,hsm,?_,hd,?_⟩
  · filter_upwards [hm,he] with q hm he
    refine ⟨hm.1,?_⟩
    intro v hv
    change intrinsicDiagonalGraph (g q) a hc (φ q) ≤ intrinsicDiagonalGraph (g q) a hc v
    rw [he,he]
    exact mul_le_mul_of_nonneg_left (hm.2 hv) (by norm_num)
  · rw [hj.iteratedDeriv_eq,iteratedDeriv_const_mul _ (hs.of_le (by decide))]
    linarith only [h₂]

def onPhase (g : ℝ → TotalMetric) (a : DiagonalAxis) (δ : ℝ) (φ : ℝ → Vec) (q : ℝ) :=
  intrinsicDiagonalGraph (g q) a (Real.cos_sq_add_sin_sq δ) (φ q)

/-- The means in Lemma 5.2 are integrals of the true second curvature
variations. One family of smooth submersion metrics realizes each channel
simultaneously at all phases. The graph is required to minimize only on the
generic phase locus where the fixed-base-point slice is transverse. -/
theorem intrinsic_diagonal_means :
    ∃ (g : DiagonalAxis → ℝ → TotalMetric) (φ : DiagonalAxis → ℝ → ℝ → Vec),
      (∀ a, ∀ᶠ q in 𝓝 0,DiagonalRealizes a q (g a q)) ∧
      (∀ a δ, sin δ≠0 → ∃ r : ℝ, 0<r ∧ φ a δ 0=0 ∧ ContDiffAt ℝ ∞ (φ a δ) 0 ∧
        (∀ᶠ q in 𝓝 0,φ a δ q∈ball 0 r ∧
          IsMinOn (intrinsicDiagonalGraph (g a q) a (Real.cos_sq_add_sin_sq δ)) (closedBall 0 r) (φ a δ q)) ∧
        deriv (φ a δ) 0=(diagonalDisplacement a (cos δ) (sin δ) (sin δ^2)).displacement ∧
        iteratedDeriv 2 (onPhase (g a) a δ (φ a δ)) 0/2=diagonalPhase a (sin δ^2)) ∧
      angularMean (fun δ=>iteratedDeriv 2 (onPhase (g .A) .A δ (φ .A δ)) 0/2)=meanAA ∧
      angularMean (fun δ=>iteratedDeriv 2 (onPhase (g .B) .B δ (φ .B δ)) 0/2)=meanBB ∧
      0<meanAA ∧ 0<meanBB := by
  classical
  choose g hg using diagonal_realization
  have hmin (a : DiagonalAxis) (δ : ℝ) (hs : sin δ≠0) :=
    intrinsic_diagonal_minimum (c:=cos δ) (s:=sin δ) (z:=sin δ^2) ⟨rfl,Real.cos_sq' δ,sq_pos_of_ne_zero hs⟩ a (hg a)
  let φ (a : DiagonalAxis) (δ : ℝ) : ℝ → Vec := if hs : sin δ≠0 then (hmin a δ hs).choose else 0
  have spec (a : DiagonalAxis) (δ : ℝ) (hs : sin δ≠0) := (hmin a δ hs).choose_spec
  have he (a : DiagonalAxis) (δ : ℝ) (hs : sin δ≠0) :
      iteratedDeriv 2 (onPhase (g a) a δ (φ a δ)) 0/2=diagonalPhase a (sin δ^2) := by
    obtain ⟨_,_,_,_,_,_,hh⟩ := spec a δ hs
    simpa only [onPhase,φ,dif_pos hs] using hh
  have ha : ∀ᵐ δ : ℝ,sin δ≠0 := by
    filter_upwards [(Set.countable_range (fun n : ℤ=>(n:ℝ)*π)).ae_notMem volume] with δ hd
    exact fun hx=>hd (Real.sin_eq_zero_iff.mp hx)
  refine ⟨g,φ,hg,?_,?_,?_,meanAA_pos,meanBB_pos⟩
  · intro a δ hs
    simpa only [onPhase,φ,dif_pos hs] using spec a δ hs
  · rw [← angularMean_faa]
    unfold angularMean
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ha] with δ hs _ using he .A δ hs
  · rw [← angularMean_fbb]
    unfold angularMean
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ha] with δ hs _ using he .B δ hs

end Petersen.Certificate.BackgroundJets
