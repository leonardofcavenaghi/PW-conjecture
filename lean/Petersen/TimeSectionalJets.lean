import Petersen.TimeAmplitudeFamily
import Petersen.DirectionalJetRegularity
import Petersen.LatitudeSectionalMinimum

/-! # The actual reduced sectional curvature jets with variable Cheeger time -/

noncomputable section
namespace Petersen.MetricFamily
open CompactPlanes Background.LatitudeSlice BackgroundCurvature Filter Topology Metric Perturbation
open scoped ContDiff

/-- The derivative is taken in amplitude at fixed time and flag. Its value
varies smoothly at every base flag in the moving-latitude construction. -/
theorem time_sectional_jets {t₀ : ℝ} (ht₀ : 0<t₀) {f : Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p, (f p).chi=0) :
    ∃ (g : TimeAmplitudes → TotalMetric) (b : TimeAmplitudes → BaseMetric),
      (∀ v, ProjectionSubmersion (g v) (b v)) ∧
      (∀ᶠ v in 𝓝 0, ∀ p X Y, (g v).inner p X Y =
        assembled (cheegerTime_pos ht₀ v) (amplitudes v.2) f 1 p X Y) ∧
      ∀ (S : Orthogonal) (c s : ℝ) (_ : c^2+s^2=1),
        ∃ (m : SliceParameters TimeAmplitudes → ℝ) (φ : SliceParameters TimeAmplitudes → Normal) (r : ℝ),
          0<r ∧ φ (sliceCenter c s)=0 ∧ ContDiffAt ℝ ∞ φ (sliceCenter c s) ∧
          (∀ᶠ a in 𝓝 (sliceCenter c s), φ a ∈ ball 0 r ∧
            ∀ (F : Axes) (h : a.2.2.2.1^2+a.2.2.2.2^2=1), a.2.1=F.p → a.2.2.1=F.b →
              m a=sliceSectional ht₀ (g a.1) (F.rotation.trans S) h (φ a) ∧
              IsMinOn (sliceSectional ht₀ (g a.1) (F.rotation.trans S) h) (closedBall 0 r) (φ a)) ∧
          ∀ (n : ℕ) (v : AmplitudeSpace), ContDiffAt ℝ ∞ (fun a : SliceParameters TimeAmplitudes =>
            iteratedDeriv n (fun q : ℝ => m (a+q • ((0,v),0))) 0) (sliceCenter c s) := by
  obtain ⟨g,b,hp,hr,hbg,he⟩ := time_amplitude_deformation ht₀ hf hχ
  refine ⟨g,b,hp,he,?_⟩
  intro S c s h
  obtain ⟨u,φ,r,hu,hR,hφ,hsm,hm⟩ := moving_sectional_minimum hr ht₀ hbg S h
  let m (a : SliceParameters TimeAmplitudes) := u (a,φ a)
  have hM : ContDiffAt ℝ ∞ m (sliceCenter c s) := hu.contDiffAt.comp _ (contDiffAt_id.prodMk hsm)
  refine ⟨m,φ,r,hR,hφ,hsm,?_,fun n v => directional_jet_smooth n hM ((0,v),0)⟩
  filter_upwards [hm] with a ha
  refine ⟨ha.1,?_⟩
  intro F h h1 h2
  obtain ⟨hv,hmin⟩ := ha.2.2 F h h1 h2
  exact ⟨hv _ (ball_subset_closedBall ha.1),hmin⟩

end Petersen.MetricFamily
