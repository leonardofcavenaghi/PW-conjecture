import Petersen.PureCFlat
import Petersen.ReflectionCDCurvature
import Petersen.AmplitudeAxialCoefficient
import Petersen.LatitudePlaneCoverage

/-! # Equatorial reflection and the normal graph at both generic test planes -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open BackgroundCurvature Reflection Perturbation MetricFamily Filter Topology Matrix
open scoped Matrix

private def baseAt (ax : Axis) {c s : ℝ} (h : c^2+s^2=1) : Total :=
  match ax with
  | .x => center h
  | .y => totalMap quarterIsometry (center h)

private def frameAt (ax : Axis) {c s : ℝ} (h : c^2+s^2=1) (a : Vec) : E₄ :=
  match ax with
  | .x => chartChange h (vector a)
  | .y => yChartChange h (vector a)

private def turn (ax : Axis) (a : Background.Total) :=
  match ax with
  | .x => a
  | .y => quarterPair a

private theorem quarter_ambient (x : Background.Total) : ambientTotal quarterIsometry x = quarterPair x := by
  have he (v : Background.Vec) : ambientMap quarterIsometry v = quarterTurn v := by
    change Cheeger.coords (Cheeger.coords.symm (quarterTurn (Cheeger.coords (Cheeger.coords.symm v)))) = _
    rw [Cheeger.coords.apply_symm_apply,Cheeger.coords.apply_symm_apply]
  exact Prod.ext (he _) (he _)

private theorem ambient_base (ax : Axis) {c s : ℝ} (h : c^2+s^2=1) :
    Cheeger.ambientPoint (baseAt ax h) = turn ax (CheegerCurvature.center c s) := by
  cases ax
  · rfl
  · change Cheeger.ambientPoint (totalMap _ _) = _
    rw [ambient_totalMap,quarter_ambient]; rfl

private theorem ambient_frame (ax : Axis) {c s : ℝ} (h : c^2+s^2=1) (a : Vec) :
    Cheeger.ambientD (baseAt ax h) (frameAt ax h a) = turn ax (CheegerCurvature.embed c s a) := by
  cases ax
  · exact ambientD_center h a
  · change Cheeger.ambientD (totalMap _ _) (tangentChange _ _ (chartChange h (vector a))) = _
    rw [ambientD_orthogonal,quarter_ambient,ambientD_center]; rfl

private theorem ref_formula (v : Background.Vec) : reflect ez v = ![v 0,v 1,-v 2] := by
  ext i
  fin_cases i <;> simp [reflect_apply,ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  ring

private theorem commute_turn (ax : Axis) (v : Background.Total) : both ez (turn ax v)=turn ax (both ez v) := by
  cases ax
  · rfl
  · apply Prod.ext <;> change reflect ez (quarterTurn _) = quarterTurn (reflect ez _) <;>
      simp [ref_formula,quarterTurn_apply]

private def normalSign (a : Vec) : Vec := ![a 0,-a 1,a 2,-a 3]

private theorem reflect_frame (ax : Axis) {c s : ℝ} (h : c^2+s^2=1) (a : Vec) :
    let p := baseAt ax h
    totalMap equatorReflection p = p ∧ tangentChange equatorReflection p (frameAt ax h a) = frameAt ax h (normalSign a) := by
  let p := baseAt ax h
  have hp : totalMap equatorReflection p = p := by
    apply Background.LatitudeSlice.ambientPoint_injective
    rw [ambient_totalMap,equatorReflection_both,ambient_base,commute_turn]
    congr 1
    exact Prod.ext (by change reflect ez _ = _; simp [CheegerCurvature.center,ref_formula])
      (by change reflect ez _ = _; simp [CheegerCurvature.center,ref_formula])
  refine ⟨hp,?_⟩
  apply Cheeger.ambientD_injective p
  calc Cheeger.ambientD p (tangentChange equatorReflection p (frameAt ax h a)) =
        Cheeger.ambientD (totalMap equatorReflection p) (tangentChange equatorReflection p (frameAt ax h a)) :=
          congrArg (fun b => Cheeger.ambientD b _) hp.symm
       _ = _ := by
         rw [ambientD_orthogonal,equatorReflection_both,ambient_frame,ambient_frame,commute_turn]
         congr 1
         apply Prod.ext <;> change reflect ez _ = _ <;> simp [ref_formula,CheegerCurvature.embed,normalSign,Matrix.cons_val_two,Matrix.cons_val_three]

private theorem axial_eq (g : TotalMetric) (ax : Axis) {c s : ℝ} (h : c^2+s^2=1) (v : Vec) :
    intrinsicAxialGraph g ax h v = 4 * curvatureNumerator g (baseAt ax h)
      (frameAt ax h ![1,v 0,0,v 1]) (frameAt ax h ![0,v 2,1,v 3]) := by cases ax <;> rfl

/-- At both axial charts, reflecting the metric sends the entire plane
graph to its negative normal displacement. -/
theorem axial_graph_sign {g k : TotalMetric}
    (he : ∀ p X Y, curvatureNumerator g (totalMap equatorReflection p)
      (tangentChange equatorReflection p X) (tangentChange equatorReflection p Y) = curvatureNumerator k p X Y)
    (ax : Axis) {c s : ℝ} (h : c^2+s^2=1) (v : Vec) :
    intrinsicAxialGraph g ax h (-v) = intrinsicAxialGraph k ax h v := by
  let x : Vec := ![1,v 0,0,v 1]
  let y : Vec := ![0,v 2,1,v 3]
  have H := he (baseAt ax h) (frameAt ax h x) (frameAt ax h y)
  rw [(reflect_frame ax h x).1,(reflect_frame ax h x).2,(reflect_frame ax h y).2] at H
  simpa only [axial_eq,normalSign,x,y,Pi.neg_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three] using congrArg (4*·) H

private theorem quarter_fst (v : Background.Total) : (quarterPair v).1 = quarterTurn v.1 := rfl
private theorem quarter_snd (v : Background.Total) : (quarterPair v).2 = quarterTurn v.2 := rfl

private theorem equatorial_turn (ax : Axis) {c s : ℝ} (h : c^2+s^2=1) :
    Background.Equatorial (turn ax (CheegerCurvature.center c s)) ez := by
  cases ax <;> constructor <;>
    norm_num [turn,CheegerCurvature.center,quarter_fst,quarter_snd,quarterTurn_apply,Matrix.vec3_dotProduct,ez,
      Matrix.cons_val_two] <;> nlinarith only [h]

private theorem angular_turn (ax : Axis) (c s a b : ℝ) :
    turn ax (CheegerCurvature.embed c s ![a,0,b,0]) ∈
      Background.angularPlane (turn ax (CheegerCurvature.center c s)) ez := by
  apply Background.mem_angularPlane.mpr
  refine ⟨a,b,?_⟩
  cases ax <;> apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [turn,CheegerCurvature.center,CheegerCurvature.embed,quarter_fst,quarter_snd,quarterTurn_apply,
      Background.angular,cross_apply,ez,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

/-- The central graph plane has identically zero curvature for every pure c
metric on either axis. This statement concerns the actual submersion metric. -/
theorem axial_pureC_zero {t : ℝ} (ht : 0<t) (c q : ℝ) {f : Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p, (f p).chi=0) (hp : FamilyPositive ht (GaugeComparison.pureC c) f q)
    (ax : Axis) {a b : ℝ} (h : a^2+b^2=1) :
    intrinsicAxialGraph (smoothTotal ht (GaugeComparison.pureC c) f q hf hp) ax h 0 = 0 := by
  rw [axial_eq]
  apply mul_eq_zero_of_right
  apply GaugeComparison.pureC_intrinsic_flat ht c f q hf hχ hp
  · rw [ambient_base]; exact equatorial_turn ax h
  · rw [ambient_frame,ambient_base]; exact angular_turn ax a b 1 0
  · rw [ambient_frame,ambient_base]; exact angular_turn ax a b 0 1

end Petersen.Certificate.BackgroundJets
