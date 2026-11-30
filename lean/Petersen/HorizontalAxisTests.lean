import Petersen.HorizontalAxisPhase
import Petersen.HorizontalAxisMinimum
import Petersen.PureAxialCubic

/-! # The two axial tests and all simultaneous longitudes in one horizontal-axis chart -/

noncomputable section
namespace Petersen.HorizontalAxis
open BackgroundCurvature Certificate.BackgroundJets MetricFamily Perturbation Manifold Filter Topology Real
open scoped ContDiff
local notation "N" => Certificate.Vec

/-- Four times the true curvature numerator in a physical angular frame
whose first longitude is θ and whose relative phase has cosine a and sine b. -/
def phaseGraph (g : TotalMetric) (θ : ℝ) {a b : ℝ} (h : a^2+b^2=1) (v : N) :=
  let R := longitude θ
  let p := center h
  let J := tangentChange R p
  4*curvatureNumerator g (totalMap R p) (J (chartChange h (vector ![1,v 0,0,v 1])))
    (J (chartChange h (vector ![0,v 2,1,v 3])))

private theorem curvature_congr {g k : TotalMetric} (he : ∀ p X Y, g.inner p X Y=k.inner p X Y)
    (p : Petersen.Total) (X Y : E₄) : curvatureNumerator g p X Y=curvatureNumerator k p X Y := by
  have hchart : chartMetric g p=chartMetric k p := funext fun _ => funext fun _ => funext fun _ => he _ _ _
  unfold curvatureNumerator; rw [hchart]

/-- For any realizing smooth family the entire physical fixed-base plane graph,
uniformly in its four normal variables, is the reference graph with inverse-rotated axis. -/
theorem phase_ray {g : AmplitudeSpace → TotalMetric} (hg : RealizesRays g) (θ c d : ℝ)
    {a b : ℝ} (h : a^2+b^2=1) : ∀ᶠ q : ℝ in 𝓝 0, ∀ v,
    phaseGraph (g (q • cdDirection c d)) θ h v =
      graph (t:=1) zero_lt_one (param h) (q • (c,d • (cos θ • ex+(-sin θ) • ey))) v := by
  have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  have hinv : (mfderiv 𝓘(ℝ,E₄) totalModel (param h) 0).IsInvertible :=
    ⟨chartChange h,(radialParam_framed_derivative (center h) (chartChange h)).symm⟩
  have hD : mfderiv 𝓘(ℝ,E₄) totalModel (param h) 0=(chartChange h).toContinuousLinearMap :=
    radialParam_framed_derivative _ _
  have hz : param h 0=center h := by rw [param,map_zero,radialParam_zero]
  filter_upwards [hg (cdDirection c d),eventually_vert_positive (t:=1) zero_lt_one ⟨0,0,c,d⟩ hf] with q hq hp v
  let k := smoothTotal (t:=1) zero_lt_one ⟨0,0,c,d⟩ uncorrected q hf hp
  have hK (p X Y) : (g (q • cdDirection c d)).inner p X Y=k.inner p X Y :=
    (hq p X Y).trans (smoothTotal_assembled _ _ _ _ hf hp p X Y).symm
  have he := intrinsic_phase (t:=1) zero_lt_one (param h) (param_smooth h) θ c d q hf (fun _ => rfl) hp 0
    (vector ![1,v 0,0,v 1]) (vector ![0,v 2,1,v 3]) hinv
  dsimp only at he
  rw [hD,hz] at he
  dsimp only [phaseGraph,graph]
  rw [curvature_congr hK]; exact congrArg (4*·) he

private theorem longitude_zero : longitude 0=LinearIsometryEquiv.refl ℝ _ := by
  apply LinearIsometryEquiv.ext
  intro x
  apply Cheeger.coords.injective
  have h₀ := rotate_apply 0 (Cheeger.coords x)
  have he : rotate 0 (Cheeger.coords x)=Cheeger.coords (longitude 0 x) := by
    change Cheeger.coords (longitude 0 (Cheeger.coords.symm (Cheeger.coords x)))=_
    rw [Cheeger.coords.symm_apply_apply]
  rw [←he,h₀]
  ext i; fin_cases i <;> simp

theorem phase_zero (g : TotalMetric) {a b : ℝ} (h : a^2+b^2=1) (v : N) :
    phaseGraph g 0 h v=intrinsicAxialGraph g .x h v := by
  let p := center h
  have hp (u : Petersen.Total) : totalMap (longitude 0) u=u := by rw [longitude_zero]; exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  have he : totalMap (longitude 0)=id := funext hp
  have hd := orthogonal_differential (longitude 0) p
  rw [he,mfderiv_id] at hd
  have hJ (X : E₄) : tangentChange (longitude 0) p X=X := by
    exact (congrArg (fun D : E₄ →L[ℝ] E₄ => D X) hd).symm
  change 4*curvatureNumerator g (totalMap (longitude 0) p) (tangentChange (longitude 0) p _)
    (tangentChange (longitude 0) p _) = _
  rw [hp,hJ,hJ]; rfl

theorem phase_quarter (g : TotalMetric) {a b : ℝ} (h : a^2+b^2=1) (v : N) :
    phaseGraph g (-π/2) h v=intrinsicAxialGraph g .y h v := by
  unfold phaseGraph
  rw [quarter_phase]; rfl

/-- Reference-chart horizontal-axis rays for the two basis vectors agree
with the actual x and y certificate test graphs at every generic phase. -/
theorem axial_test_ray {g : AmplitudeSpace → TotalMetric} (hg : RealizesRays g) (c d : ℝ) (ax : Axis)
    {a b : ℝ} (h : a^2+b^2=1) : ∀ᶠ q : ℝ in 𝓝 0, ∀ v,
      intrinsicAxialGraph (g (q • cdDirection c d)) ax h v =
        graph (t:=1) zero_lt_one (param h) (q • (c,d • (match ax with | .x => ex | .y => ey))) v := by
  cases ax with
  | x =>
    filter_upwards [phase_ray hg 0 c d h] with q hq v
    simpa only [phase_zero,cos_zero,sin_zero,one_smul,neg_zero,zero_smul,add_zero] using hq v
  | y =>
    filter_upwards [phase_ray hg (-π/2) c d h] with q hq v
    have hv := hq v
    rw [phase_quarter] at hv
    simpa only [neg_div,cos_neg,sin_neg,cos_pi_div_two,sin_pi_div_two,zero_smul,neg_neg,one_smul,zero_add] using hv

end Petersen.HorizontalAxis
