import Petersen.PositiveDiagonalCorrections
import Petersen.AngularLatitudeMinimum

/-! # Universal phases on one fixed orientation of the original global metric -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart AngularVariation Filter Topology Metric
open GaugeComparison Certificate.BackgroundJets Coefficients BackgroundCurvature CompactPlanes FixedLatitude
open Real (sin cos)
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total
local notation "P₀" => Certificate.CheegerCurvature.center

/-- Both diagonal-channel projections are nonzero in this fixed flag frame. -/
def profileFrame : Background.LatitudeSlice.Axes :=
  ⟨ez,![(3:ℝ)/5,4/5,0],by norm_num [ez,lengthSq,dotProduct,Fin.sum_univ_three,Matrix.cons_val]; change (1:ℝ)*1=1; norm_num,
    by norm_num [lengthSq,dotProduct,Fin.sum_univ_three,Matrix.cons_val]; rfl,
    by norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val]; exact Or.inr rfl⟩

def profilePoint (δ : ℝ) := move profileFrame.linear (P₀ (cos δ) (sin δ))
def profileNormal := profileFrame.linear ez

theorem profile_equatorial (δ : ℝ) : Equatorial (profilePoint δ) profileNormal :=
  rotated_equatorial profileFrame (center_equatorial (Real.cos_sq_add_sin_sq δ))

/-- The angular phase weights in this physical family are exactly A,B
after one constant rescaling of the original amplitudes. -/
def profileAmplitudes (A B : ℝ) : Amplitudes := ⟨5/3*A,5/4*B,0,0⟩

theorem physical_phase_quadratic {t : ℝ} (ht : 0<t) (δ : ℝ) (hn : sin δ≠0) (A B : ℝ) {G : Family}
    (hG : ChartRealizes (profile_equatorial δ) ht (profileAmplitudes A B) uncorrected G) :
    iteratedDeriv 2 (longitudeMinimum G 1) 0/2=
      A^2*phaseQuadratic ht 1 0 1 δ+B^2*phaseQuadratic ht 0 1 1 δ+2*A*B*mixedPhase ht 1 δ := by
  let hp:=profile_equatorial δ
  have hdot : (profilePoint δ).1 ⬝ᵥ (profilePoint δ).2=cos δ := by
    change profileFrame.linear _ ⬝ᵥ profileFrame.linear _=_
    rw [profileFrame.preserves_dot]
    simp [Certificate.CheegerCurvature.center,dotProduct,Fin.sum_univ_three]
  have hgen : ((profilePoint δ).1 ⬝ᵥ (profilePoint δ).2)^2<1 := by
    rw [hdot]; nlinarith [Real.cos_sq_add_sin_sq δ,sq_pos_of_ne_zero hn]
  obtain ⟨r,hr,hQ⟩:=projected_quadratic hp ht (background_growth hp ht hgen)
  have he (V : Axes) : secondMinimum (profilePoint δ) profileNormal ht V r=secondMinimum (profilePoint δ) profileNormal ht V 1 := by
    rw [secondMinimum,secondMinimum,(minimum_radius hp ht hgen V hr zero_lt_one).iteratedDeriv_eq 2]
  have hF (a b : ℝ) : normalizedSecond (profilePoint δ) profileNormal ht r a b=phaseQuadratic ht a b 1 δ := by
    refine (he (a • profileNormal,b • profileNormal)).trans ?_
    exact (normalized_rotate profileFrame _ _ ht 1 a b).trans (normalized_phase_center δ ht 1 a b).symm
  have hnormal : profileNormal=![(3:ℝ)/5,4/5,0] := by simp [profileNormal,profileFrame,Background.LatitudeSlice.Axes.linear,ez]
  have h₁ : profileNormal ⬝ᵥ ((5/3*A) • ex)=A := by rw [hnormal]; simp [ex,dotProduct,Fin.sum_univ_three]; ring
  have h₂ : profileNormal ⬝ᵥ ((5/4*B) • ey)=B := by rw [hnormal]; simp [ey,dotProduct,Fin.sum_univ_three]; ring
  rw [(original_minimum hG 1).iteratedDeriv_eq 2]
  exact (he _).symm.trans (by simpa only [h₁,h₂,hF,mixedPhase] using hQ ((5/3*A) • ex,(5/4*B) • ey))

/-- Each such fixed-orientation profile is also the phase jet of the
moving sectional minimum of one global submersion family. -/
theorem physical_moving_profile {t : ℝ} (ht : 0<t) (A B : ℝ) {g : ℝ → TotalMetric} (hg : ChartsRegular g)
    (he : ∀ᶠ q in 𝓝 0,∀ p X Y,(g q).inner p X Y=assembled ht (profileAmplitudes A B) uncorrected q p X Y)
    (δ : ℝ) (hs : sin δ≠0) (M : SectionalMinimum ht g profileFrame.rotation (cos δ) (sin δ)) :
    1/(1+2*t)*(partialTime 2 M.value (0,centralFlag (cos δ) (sin δ)))/2=
      A^2*phaseQuadratic ht 1 0 1 δ+B^2*phaseQuadratic ht 0 1 1 δ+2*A*B*mixedPhase ht 1 δ := by
  have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  let hp:=profile_equatorial δ
  obtain ⟨G,hG,hchart⟩:=hg (sphereParam hp) (sphereParam_smooth hp)
  have hreal : ChartRealizes hp ht (profileAmplitudes A B) uncorrected G := by
    filter_upwards [he] with q hq x U V
    exact (congrFun (congrFun (congrFun (hchart q) x) U) V).trans (hq _ _ _)
  have hb:=corrected_angular_minimum_jets ht (Real.cos_sq_add_sin_sq δ) hs profileFrame (profileAmplitudes A B) hf hg M he hG
    (Eventually.of_forall hchart) (r:=1) zero_lt_one
  rw [←hb.1]
  exact physical_phase_quadratic ht δ hs A B hreal

end Petersen.DiagonalAxes
