import Petersen.DiagonalAxisRelative
import Petersen.IntrinsicDiagonalMinimum
import Petersen.AngularFixedPlane

/-! # Identification of the two universal diagonal phase functions with Appendix A -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart FlatCoordinates Filter Topology Metric
open BackgroundCurvature Certificate.BackgroundJets
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total
local notation "Coords" => Certificate.Vec
local notation "P₀" => Certificate.CheegerCurvature.center

def unitAxes (a : DiagonalAxis) : Axes := (a.amplitudes.A • ez,a.amplitudes.B • ez)

private theorem move_unitAxes (a : DiagonalAxis) :
    move a.axes.linear (unitAxes a)=(a.amplitudes.A • ex,a.amplitudes.B • ey) := by
  have he := (a.axes.ambient_rotation ez).symm.trans (diagonal_axis_image a)
  cases a <;> simp [move,unitAxes,DiagonalAxis.amplitudes,DiagonalAxis.target] at he ⊢ <;> exact he

/-- The angular graph, with frame (K_b,-J_b), agrees on every tilt with
the intrinsic graph used in the exact third- and second-order certificates.
The factor four is the squared determinant of the frame change. -/
theorem graph_matches_certificate {c s : ℝ} (h : c^2+s^2=1) (a : DiagonalAxis)
    (q : ℝ) {g : TotalMetric} (hg : DiagonalRealizes a q g)
    (hpos : FamilyPositive (t:=1) zero_lt_one a.amplitudes uncorrected q) (v : Coords) :
    graph (P₀ c s) ez (t:=1) zero_lt_one (unitAxes a) q (angularTilt v)=intrinsicDiagonalGraph g a h v := by
  let F := a.axes
  let P := move F.linear (P₀ c s)
  let b := F.linear ez
  let hp : Equatorial P b := rotated_equatorial F (center_equatorial h)
  let ρ := sphereParam hp
  obtain ⟨_,_,hg⟩:=hg
  have aeq : (⟨a.amplitudes.A,a.amplitudes.B,0,0⟩ : Amplitudes)=a.amplitudes := by cases a <;> rfl
  have hp' : FamilyPositive (t:=1) zero_lt_one ⟨a.amplitudes.A,a.amplitudes.B,0,0⟩ (fun _=>⟨0,0,0,0,0,0⟩) q := by
    rw [aeq]; exact hpos
  have hF : tensor (field (P₀ c s) ez (t:=1) zero_lt_one (unitAxes a) q)=paramTensor g ρ := by
    rw [←field_rotate F (P₀ c s) ez _ (unitAxes a) q,show move F.linear (unitAxes a)=_ from move_unitAxes a]
    funext x U V
    exact (field_original hp zero_lt_one _ _ q hp' x U V).trans ((aeq ▸ hg _ _ _).symm)
  change coordinateCurvature _ 0 _ _=_
  rw [hF]
  exact angularGraph_eq_four_numerator h F g v

/-- The fixed-ball infimum of the true angular graph has the same normalized
second derivative as the Appendix A stationary branch. -/
theorem center_second_certificate {c s z : ℝ} (h : Certificate.GenericAngle c s z) (a : DiagonalAxis) :
    secondMinimum (P₀ c s) ez (t:=1) zero_lt_one (unitAxes a) 1=diagonalPhase a z := by
  have hc : c^2+s^2=1 := by linarith only [h.cos_sq,h.sin_sq]
  have hgen : ((P₀ c s).1 ⬝ᵥ (P₀ c s).2)^2<1 := by
    simpa [Certificate.CheegerCurvature.center,dotProduct,Fin.sum_univ_three] using (show c^2<1 by linarith only [h.cos_sq,h.pos])
  obtain ⟨g,hg⟩:=diagonal_realization a
  obtain ⟨φ,r,hr,hφ,hsm,hm,_,h₂⟩:=intrinsic_diagonal_minimum h a hg
  have hto : Tendsto angularTilt.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using angularTilt.symm.continuous.tendsto 0
  obtain ⟨R,hR,hRr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hto.eventually (closedBall_mem_nhds 0 hr))
  have hsmall : ∀ᶠ q in 𝓝 0,angularTilt (φ q) ∈ closedBall 0 R := by
    apply Filter.Tendsto.eventually _ (closedBall_mem_nhds 0 hR)
    simpa only [Function.comp_apply,hφ,map_zero] using (angularTilt.continuousAt.comp hsm.continuousAt).tendsto
  have hf : SmoothCorrections uncorrected := by constructor <;> exact contMDiff_const
  have he : minimum (P₀ c s) ez (t:=1) zero_lt_one (unitAxes a) R =ᶠ[𝓝 0]
      fun q=>intrinsicDiagonalGraph (g q) a hc (φ q) := by
    filter_upwards [hsmall,hm,hg,eventually_vert_positive (t:=1) zero_lt_one a.amplitudes hf] with q hq hm hg hpos
    have he := graph_matches_certificate hc a q hg hpos
    rw [minimum_eq hq,he]
    intro v hv
    change graph _ _ _ _ _ _≤graph _ _ _ _ _ v
    rw [he,←angularTilt.apply_symm_apply v,he]
    exact hm.2 (hRr hv)
  rw [secondMinimum,(minimum_radius (center_equatorial hc) (t:=1) zero_lt_one hgen _ zero_lt_one hR).iteratedDeriv_eq 2,he.iteratedDeriv_eq 2]
  exact h₂

open Real
theorem normalized_phase_center (δ : ℝ) {t : ℝ} (ht : 0<t) (r A B : ℝ) :
    phaseQuadratic ht A B r δ=normalizedSecond (P₀ (cos δ) (sin δ)) ez ht r A B := by
  let hp := phasePair_equatorial δ
  let F : Background.LatitudeSlice.Axes := ⟨(phasePair δ).1,ez,hp.first_unit,hp.axis_unit,hp.first_perp⟩
  have he : move F.linear (P₀ (cos δ) (sin δ))=phasePair δ := by
    apply Prod.ext <;> ext i <;> fin_cases i <;>
      simp [move,F,Background.LatitudeSlice.Axes.linear,Background.LatitudeSlice.Axes.a,
        phasePair,Certificate.CheegerCurvature.center,ex,ez,cross_apply] <;> nlinarith [cos_sq_add_sin_sq δ]
  have hz : F.linear ez=ez := by simp [F,Background.LatitudeSlice.Axes.linear,ez]
  have hh:=normalized_rotate F (P₀ (cos δ) (sin δ)) ez ht r A B
  rw [he,hz,normalized_canonical] at hh
  exact hh

theorem phase_second_certificate (a : DiagonalAxis) (δ : ℝ) (hs : sin δ≠0) :
    phaseQuadratic (t:=1) zero_lt_one a.amplitudes.A a.amplitudes.B 1 δ=diagonalPhase a (sin δ^2) := by
  rw [normalized_phase_center]
  exact center_second_certificate ⟨rfl,Real.cos_sq' δ,sq_pos_of_ne_zero hs⟩ a

end Petersen.DiagonalAxes
