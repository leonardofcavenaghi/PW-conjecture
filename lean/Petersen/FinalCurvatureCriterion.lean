import Petersen.PhysicalCubicCorrection
import Petersen.CubicQuadraticGerm
import Petersen.SignedSectionalPositivity
import Petersen.SectionFiveMoving

/-! # The main theorem from the uncorrected quadratic lower bound and cubic mean -/

noncomputable section
namespace Petersen
open Background BackgroundCurvature Background.LatitudeSlice MetricFamily Perturbation CompactPlanes Filter Topology
open scoped ContDiff Matrix

private theorem continuous_jet_at_central {t c s : ℝ} {ht : 0<t} {g : ℝ → TotalMetric} {S : Orthogonal}
    (M : SectionalMinimum ht g S c s) (n : ℕ) :
    ContinuousAt (fun k => partialTime n M.value (0,k)) (centralFlag c s) := by
  let d : ℝ × SliceFlags := (1,0)
  have H := (directional_jet_smooth n M.value_smooth d).continuousAt.comp
    (f:=fun k : SliceFlags => ((0:ℝ),k)) (continuous_const.prodMk continuous_id).continuousAt
  convert H using 1
  funext k
  change iteratedDeriv n (fun q => M.value (q,k)) 0=iteratedDeriv n (fun q : ℝ => M.value ((0,k)+q • d)) 0
  congr 1
  funext q
  simp [d]

/-- Theorem 1.1 follows from two scalar estimates for one choice of amplitudes
and second-order corrections. The quadratic bound uses the true minimizing
sectional curvature on each oriented flat flag. The cubic hypothesis uses only
the physical mean before adding χ. All correction, minimization, sign choice,
compactness and submersion steps are supplied by the conclusion. -/
theorem main_of_quadratic_bound_and_cubic_mean (N : ℕ) (hN : 0<N) (ht : 0<Fourier.parameter N)
    (v : AmplitudeSpace) {f : Total → CorrectionValues} (hf : SmoothCorrections f) (hχ₀ : ∀ p, (f p).chi=0)
    {κ : ℝ} (hκ : 0<κ)
    (hQ : ∀ (F : Axes), 0≤F.b ⬝ᵥ north → ∀ (c s : ℝ) (h : c^2+s^2=1),
      κ*((F.b 0)^2+(F.b 1)^2) ≤ flagJet ht v hf F.rotation h 2)
    (hμ : Fourier.angularMean (torusCubic ht v hf) ≠ 0) : ProposedMainTheorem := by
  obtain ⟨χ,hχ,hC⟩ := equatorial_cubic_is_mean N hN ht v hf hχ₀
  let f' := withChi f χ
  have hf' : SmoothCorrections f' := smooth_withChi hf hχ
  have he₀ : withChi f' (fun _ => 0)=f := by
    funext p
    unfold withChi
    cases H : f p
    simpa [f',withChi,H] using (hχ₀ p).symm
  obtain ⟨g,b,hs,he,hbg,hr⟩ := smooth_deformation ht (amplitudes v) hf'
  obtain ⟨g₀,_,_,he₀',hbg₀,hr₀⟩ := smooth_deformation ht (amplitudes v) hf
  let μ := Fourier.angularMean (torusCubic ht v hf)
  have hscale : 0<1+2*Fourier.parameter N := by positivity
  apply positive_of_nonzero_cubic ht hr hbg hs (μ:=6*((1+2*Fourier.parameter N)*μ))
    (mul_ne_zero (by norm_num) (mul_ne_zero hscale.ne' hμ))
  intro F hn c s h M
  let M₀ := sectionalMinimum ht hr₀ hbg₀ F.rotation h
  have h₂ := cubic_quadratic_near ht v hf' he (he₀.symm ▸ he₀') F.rotation h M M₀
  let P (b : Vec) (z : ℝ) := 0≤b ⬝ᵥ north → κ*((b 0)^2+(b 1)^2)≤z
  have hu := nearby_jet_property hr₀ hbg₀ 2 P (fun A c s h K hA => by
    exact (hQ A hA c s h).trans_eq (flagJet_eq ht v hf A.rotation h he₀' K 2)) F h M₀
  have hfirst := M.first_zero ht hbg (flat_sectional_first ht _ hf' hr he)
  have hcentral := (hQ F hn c s h).trans_eq (flagJet_eq ht v hf F.rotation h he₀' M₀ 2)
  constructor
  · by_cases hF : F.b=ez
    · let L := F.linear.toContinuousLinearMap
      have hL : Continuous (fun k : SliceFlags => (L k.2.1) ⬝ᵥ north) := by
        have hh : Continuous (fun k : SliceFlags => north ⬝ᵥ (L k.2.1)) := (Cheeger.dotB north).continuous.comp (L.continuous.comp continuous_snd.fst)
        simpa only [dotProduct_comm north] using hh
      have hpositive : 0 < (L (centralFlag c s).2.1) ⬝ᵥ north := by
        change 0<F.linear ![0,0,1] ⬝ᵥ north
        rw [F.linear_b,hF]; norm_num [ez,north,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
      filter_upwards [hfirst,h₂,hu,continuousAt_const.eventually_lt hL.continuousAt hpositive] with k h₁ h₂ hlow hpos hv
      refine ⟨h₁ hv,?_⟩
      rw [h₂ hv]
      exact (mul_nonneg hκ.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (hlow hv hpos.le)
    · have hnonneg := (mul_nonneg hκ.le (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hcentral
      have hpos := hnonneg.lt_of_ne' (fun he => hF (DiagonalAxes.north_of_coercive_zero F hn hκ hcentral he))
      filter_upwards [hfirst,h₂,continuousAt_const.eventually_lt (continuous_jet_at_central M₀ 2) hpos] with k h₁ he hpositive hv
      exact ⟨h₁ hv,(he hv).symm ▸ hpositive.le⟩
  · intro hz
    have hv : centralFlag c s∈validFlags := ⟨originAxes,rfl,rfl,h⟩
    have hz₀ := (h₂.self_of_nhds hv).symm.trans hz
    have hl := (hQ F hn c s h).trans_eq ((flagJet_eq ht v hf F.rotation h he₀' M₀ 2).trans hz₀)
    have hb : F.b=ez := DiagonalAxes.north_of_coercive_zero F hn hκ hl rfl
    have hfinal := hC g he F hb c s h M
    linarith only [hfinal]

end Petersen
