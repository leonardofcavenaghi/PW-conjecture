import Petersen.PureTorusCubic
import Petersen.QuadraticFlagBound
import Petersen.TorusCubicPolarization
import Petersen.TorusShearMean

/-! # The mean of the actual moving sectional cubic on the equatorial torus -/

noncomputable section
open Filter Topology Metric MeasureTheory Real
open scoped ContDiff Matrix
namespace Petersen.CompactPlanes
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily
open HorizontalAxis Certificate.BackgroundJets FixedLatitude DiagonalAxes

/-- The local Section 6 estimate for the quadratic jet along a physical
amplitude ray. The transverse normal is expressed in the equatorial frame.
Only generic phases enter the fixed-base comparisons. -/
def EquatorialTiltBound {t : ℝ} (ht : 0<t) (v : AmplitudeSpace)
    {f : Petersen.Total → Perturbation.CorrectionValues} (hf : SmoothCorrections f) : Prop :=
  ∀ θ δ : ℝ, sin δ≠0 → ∃ C : ℝ, ∀ᶠ k in 𝓝 (centralFlag (cos δ) (sin δ)),
    ∀ F : LatitudeSlice.Axes, F.p=k.1 → F.b=k.2.1 → ∀ h : k.2.2.1^2+k.2.2.2^2=1,
      |flagJet ht v hf (F.rotation.trans (longitude θ)) h 2|≤C*tiltSq k

private theorem phaseGraph_congr {g k : TotalMetric} (he : ∀ p X Y, g.inner p X Y=k.inner p X Y)
    (θ : ℝ) {a b : ℝ} (h : a^2+b^2=1) (v : Normal) :
    phaseGraph g θ h v=phaseGraph k θ h v := by
  let p := (FixedLatitude.plane (longitude θ) h v).p
  have he' : chartMetric g p=chartMetric k p := funext fun _ => funext fun _ => funext fun _ => he _ _ _
  change 4*curvatureNumerator g p _ _=4*curvatureNumerator k p _ _
  simp only [curvatureNumerator,he']

private theorem phaseGraph_angle {a b : ℝ} (h : a^2+b^2=1) (θ : ℝ) (g : ℝ → TotalMetric) (q : ℝ) (z : Normal) :
    phaseGraph (g q) θ h z=angleNum (rotated_equatorial (longitudeAxes θ) (center_equatorial h)) g (q,angularTilt z) :=
  (angularGraph_eq_four_numerator h (longitudeAxes θ) (g q) z).symm

private theorem cubic_at_phase {g : AmplitudeSpace → TotalMetric} (hg : RealizesRays g)
    {φ : ℝ → Parameters → Certificate.Vec} (c d θ δ : ℝ) (hδ : sin δ≠0)
    (hf : SmoothCorrections uncorrected) (hbound : EquatorialTiltBound (t:=1) zero_lt_one (cdDirection c d) hf)
    {r : ℝ} (hφ₀ : φ δ 0=0) (hφ : ContDiffAt ℝ ∞ (φ δ) 0)
    (hmin : ∀ᶠ q : ℝ in 𝓝 0, φ δ (q • phaseDirection c d θ)∈ball 0 r ∧
      IsMinOn (phaseGraph (g (q • cdDirection c d)) θ (cos_sq_add_sin_sq δ))
        (closedBall 0 r) (φ δ (q • phaseDirection c d θ))) :
    torusCubic (t:=1) zero_lt_one (cdDirection c d) hf (θ,θ+δ)=phaseCubic g φ c d δ θ := by
  let v := cdDirection c d
  let F := longitudeAxes θ
  let h := cos_sq_add_sin_sq δ
  let ψ := fun q : ℝ => φ δ (q • phaseDirection c d θ)
  have hψ : ContDiffAt ℝ ∞ ψ 0 := by
    have hs : ContDiffAt ℝ ∞ (fun q : ℝ => q • phaseDirection c d θ) 0 := contDiffAt_id.smul contDiffAt_const
    have hx : ContDiffAt ℝ ∞ (φ δ) ((0:ℝ) • phaseDirection c d θ) := by simpa only [zero_smul ℝ (phaseDirection c d θ)] using hφ
    exact hx.comp 0 hs
  have hψ₀ : ψ 0=0 := by simp [ψ,hφ₀]
  obtain ⟨k,_,_,he,hbg,hreg⟩ := smooth_deformation (t:=1) zero_lt_one (amplitudes v) hf
  let M := sectionalMinimum (t:=1) zero_lt_one hreg hbg F.rotation h
  have hkg : ∀ᶠ q in 𝓝 0, ∀ p X Y,(k q).inner p X Y=(g (q • v)).inner p X Y := by
    filter_upwards [he,hg v] with q h₁ h₂ p X Y using (h₁ p X Y).trans (h₂ p X Y).symm
  let L := fixedArea k F.rotation h * fixedSec k F.rotation h
  have hL : ContDiff ℝ ∞ L := (fixed_smooth hreg F.rotation h).1.mul (fixed_smooth hreg F.rotation h).2
  have hgraph : ∀ᶠ q in 𝓝 0,∀ z : Normal,phaseGraph (g (q • v)) θ h z=L (q,z) := by
    filter_upwards [hkg] with q hq z
    exact (phaseGraph_congr (fun _ _ _ => (hq _ _ _).symm) θ h z).trans
      ((phaseGraph_angle h θ k q z).trans (angleNum_tilt h F k q z))
  have hstat : ∀ᶠ q in 𝓝 0, normalDifferential L (q,ψ q)=0 := by
    filter_upwards [hmin,hgraph] with q hm hg
    rw [normalDifferential_eq hL]
    have hsmall : IsLocalMin (phaseGraph (g (q • v)) θ h) (ψ q) :=
      hm.2.isLocalMin (closedBall_mem_nhds_of_mem hm.1)
    rw [funext hg] at hsmall
    exact hsmall.fderiv_eq_zero
  have hj := angular_stationary_jets_critical (t:=1) zero_lt_one h hδ F hreg M hbg
    (flat_sectional_first (t:=1) zero_lt_one (amplitudes v) hf hreg he) (hψ.of_le (by decide)) hψ₀ hstat
  obtain ⟨C,hC⟩ := hbound θ δ hδ
  have hQ : ∀ᶠ k in 𝓝 (centralFlag (cos δ) (sin δ)), k∈validFlags → |partialTime 2 M.value (0,k)|≤C*tiltSq k := by
    filter_upwards [hC,M.nearby_flagJets (t:=1) zero_lt_one v hf h hreg he 2] with k hC hnear ⟨G,hp,hb,hv⟩
    rw [←hnear G hp hb hv]
    exact hC G hp hb hv
  obtain ⟨hz,hcrit⟩ := criticalOnFlags_of_tiltSq h hQ
  have hjet := hj.2 hz hcrit
  have hder : (fun q => phaseGraph (g (q • v)) θ h (ψ q)) =ᶠ[𝓝 0]
      fun q => angleNum (rotated_equatorial F (center_equatorial h)) k (q,angularTilt (ψ q)) :=
    hkg.mono (fun q he => (phaseGraph_congr (fun _ _ _ => (he _ _ _).symm) θ h (ψ q)).trans (phaseGraph_angle h θ k q _))
  have hh := flagJet_eq (t:=1) zero_lt_one v hf F.rotation h he M 3
  unfold torusCubic torusJet
  simp only [add_sub_cancel_left]
  change flagJet _ v hf F.rotation h 3/(6*(1+2*(1:ℝ)))=iteratedDeriv 3 (fun q => phaseGraph (g (q • v)) θ h (ψ q)) 0 / 6
  rw [hh,hder.iteratedDeriv_eq,hjet]
  ring

/-- Under the Section 6 quadratic tilt estimate, the actual minimized
cubic in the physical angular area normalization has mean c d²/144. -/
theorem torusCubic_pure_mean (c d : ℝ) (hf : SmoothCorrections uncorrected)
    (hbound : EquatorialTiltBound (t:=1) zero_lt_one (cdDirection c d) hf) :
    Fourier.angularMean (torusCubic (t:=1) zero_lt_one (cdDirection c d) hf)=c*d^2/144 := by
  obtain ⟨g,b,φ,_,hg,hmin,hmean,_⟩ := minimizing_torus_cubic_mean
  let u := torusCubic (t:=1) zero_lt_one (cdDirection c d) hf
  have hu : Continuous u := (torusCubic_smooth (t:=1) zero_lt_one (cdDirection c d) hf (fun _ => rfl)).continuous
  rw [Fourier.angularMean_shear hu (torusCubic_periodic (t:=1) zero_lt_one (cdDirection c d) hf).2]
  have hd (δ : ℝ) (hδ : sin δ≠0) : Coefficients.angularMean (fun θ => u (θ,θ+δ))=c*d^2/144 := by
    obtain ⟨r,hr,h₀,hφ,hm⟩ := hmin δ hδ
    exact (congrArg Coefficients.angularMean (funext fun θ => cubic_at_phase hg c d θ δ hδ hf hbound h₀ hφ (hm c d θ))).trans (hmean c d δ hδ)
  have hi : (∫ δ in (0:ℝ)..2*π, Coefficients.angularMean (fun θ => u (θ,θ+δ)))=∫ _ in (0:ℝ)..2*π,c*d^2/144 := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_range (fun n : ℤ => (n:ℝ)*π)).ae_notMem volume] with δ hδ _
    exact hd δ (fun hz => hδ (sin_eq_zero_iff.mp hz))
  change (∫ δ in (0:ℝ)..2*π, Coefficients.angularMean (fun θ => u (θ,θ+δ)))/(2*π)=_
  rw [hi,intervalIntegral.integral_const]
  simp [smul_eq_mul,Real.pi_ne_zero]

end Petersen.CompactPlanes
