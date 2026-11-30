import Petersen.AmplitudeCurvature

/-! # The exact axial coefficient as an evaluation of the reduced trilinear form -/

noncomputable section
open Filter Topology Metric
open scoped ContDiff
namespace Petersen.Certificate.BackgroundJets
open MetricFamily

theorem min_germ {W : Type*} [NormedAddCommGroup W] {u k : ℝ → W → ℝ}
    {φ ψ : ℝ → W} {r R : ℝ} (hr : 0<r) (hR : 0<R)
    (hφ : Tendsto φ (𝓝 0) (𝓝 0)) (hψ : Tendsto ψ (𝓝 0) (𝓝 0))
    (hm : ∀ᶠ q in 𝓝 0, IsMinOn (u q) (closedBall 0 r) (φ q))
    (hn : ∀ᶠ q in 𝓝 0, IsMinOn (k q) (closedBall 0 R) (ψ q))
    (he : ∀ᶠ q in 𝓝 0, ∀ v, u q v = k q v) :
    (fun q => u q (φ q)) =ᶠ[𝓝 0] fun q => k q (ψ q) := by
  filter_upwards [hm,hn,he,hφ (closedBall_mem_nhds _ hR),hψ (closedBall_mem_nhds _ hr)] with q hm hn he hφ hψ
  exact le_antisymm ((hm hψ).trans_eq (he _)) ((hn hφ).trans_eq (he _).symm)

/-- For the same genuine family on the entire four-dimensional amplitude
space, the quadratic form vanishes at (0,0,1,1) and the normalized cubic
form evaluates to 1/144 at both axial charts. -/
theorem amplitude_axial_coefficients :
    ∃ (g : AmplitudeSpace → TotalMetric) (b : AmplitudeSpace → BaseMetric),
      (∀ v, ProjectionSubmersion (g v) (b v)) ∧
      (∀ v : AmplitudeSpace, ∀ᶠ q : ℝ in 𝓝 0, ∀ p X Y, (g (q • v)).inner p X Y =
        assembled (t:=1) zero_lt_one (amplitudes v) uncorrected q p X Y) ∧
      AmplitudeChartRegular g ∧
      (∀ p X Y, (g 0).inner p X Y = (Cheeger.totalMetric (t:=1) zero_lt_one).inner p X Y) ∧
      ∀ c s z (h : GenericAngle c s z) (ax : Axis),
      let hc : c^2+s^2=1 := by linarith only [h.sin_sq,h.cos_sq]
      let u := fun (w : AmplitudeSpace) (v : Vec) => intrinsicAxialGraph (g w) ax hc v
      ∃ (φ : AmplitudeSpace → Vec) (r : ℝ), 0<r ∧ φ 0=0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
        (∀ᶠ v in 𝓝 0, IsMinOn (u v) (closedBall 0 r) (φ v)) ∧
        (∀ (n : ℕ) (v : AmplitudeSpace), iteratedDeriv n (fun q : ℝ => u (q • v) (φ (q • v))) 0 =
          iteratedFDeriv ℝ n (fun w => u w (φ w)) 0 (fun _ => v)) ∧
        iteratedFDeriv ℝ 2 (fun w => u w (φ w)) 0 (fun _ => axialDirection) / 2 = 0 ∧
        iteratedFDeriv ℝ 3 (fun w => u w (φ w)) 0 (fun _ => axialDirection) / 6 = 1/144 := by
  have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  obtain ⟨g,b,hsub,hrays,h₀,hcharts⟩ := amplitude_deformation (t:=1) zero_lt_one hf (fun _ => rfl)
  obtain ⟨k,hk,hkm⟩ := intrinsic_axial_minima
  refine ⟨g,b,hsub,hrays,hcharts,h₀,?_⟩
  intro c s z h ax
  dsimp only
  have hc : c^2+s^2=1 := by linarith only [h.sin_sq,h.cos_sq]
  let u := fun w v => intrinsicAxialGraph (g w) ax hc v
  obtain ⟨φ,r,hr,hφ,hsm,hm,hjets⟩ := intrinsic_amplitude_minimum hcharts h₀ h ax
  obtain ⟨ψ,R,hR,hψ,hsψ,hn,_,h₂,h₃⟩ := hkm c s z h ax
  have hl : Tendsto (fun q : ℝ => q • axialDirection) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.smul (continuous_const (y:=axialDirection))).tendsto (0:ℝ)
  have hφt : Tendsto φ (𝓝 0) (𝓝 0) := by simpa only [hφ] using hsm.continuousAt.tendsto
  have hψt : Tendsto ψ (𝓝 0) (𝓝 0) := by simpa only [hψ] using hsψ.continuousAt.tendsto
  have he : ∀ᶠ q : ℝ in 𝓝 0, ∀ v, u (q • axialDirection) v = intrinsicAxialGraph (k q) ax hc v := by
    filter_upwards [hrays axialDirection,hk] with q hq hq' v
    obtain ⟨_,_,he⟩ := hq'
    have hb (p : Total) : chartMetric (g (q • axialDirection)) p = chartMetric (k q) p :=
      funext fun _ => funext fun _ => funext fun _ => (hq _ _ _).trans (he _ _ _).symm
    cases ax <;> simp only [u,intrinsicAxialGraph,curvatureNumerator,hb]
  have hval := min_germ hr hR (hφt.comp hl) hψt ((hl.eventually hm).mono fun _ h => h.2)
    (hn.mono fun _ h => h.2) he
  refine ⟨φ,r,hr,hφ,hsm,hm.mono (fun _ h => h.2),hjets,?_,?_⟩
  · exact (congrArg (·/2) ((hjets 2 axialDirection).symm.trans (hval.iteratedDeriv_eq 2))).trans h₂
  · exact (congrArg (·/6) ((hjets 3 axialDirection).symm.trans (hval.iteratedDeriv_eq 3))).trans h₃

end Petersen.Certificate.BackgroundJets
