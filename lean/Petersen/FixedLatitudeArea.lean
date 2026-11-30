import Petersen.AngularFixedPlane
import Petersen.FixedLatitudeField

/-! # Squared angular-frame area and growth of the fixed-base sectional curvature -/

noncomputable section
open Filter Topology Matrix
open scoped Matrix ContDiff
namespace Petersen.FixedLatitude
open Background BackgroundCurvature Background.LatitudeSlice CompactPlanes DiagonalAxes AngularChart Antipodal
local notation "P₀" => Certificate.CheegerCurvature.center

def fixedSec (g : ℝ → TotalMetric) (S : Orthogonal) {a b : ℝ} (h : a^2+b^2=1) (p : Pair) :=
  sectional (g p.1) (plane S h p.2)

def fixedArea (g : ℝ → TotalMetric) (S : Orthogonal) {a b : ℝ} (h : a^2+b^2=1) (p : Pair) :=
  4*areaSq (g p.1) (plane S h p.2)

/-- Global smoothness of true curvature and area on the fixed-base graph
for a chart-regular family. Its angular minor stays nonzero on the whole chart. -/
theorem fixed_smooth {g : ℝ → TotalMetric} (hg : ChartsRegular g) (S : Orthogonal) {a b : ℝ} (h : a^2+b^2=1) :
    ContDiff ℝ ∞ (fixedArea g S h) ∧ ContDiff ℝ ∞ (fixedSec g S h) := by
  let p := totalMap S (center h)
  let J := tangentChange S (center h)
  let D : E₄ →L[ℝ] Background.Total := Cheeger.ambientD p
  let P := Cheeger.ambientPoint p
  obtain ⟨K,B,U,hK,hB,hU,he⟩ := ambient_germs hg p
  have hval (s A B) := he p (mem_of_mem_nhds hU) s A B
  let x := fun v => D (J (X h v))
  let y := fun v => D (J (Y h v))
  have hx : ContDiff ℝ ∞ x := D.contDiff.comp (J.toContinuousLinearMap.contDiff.comp (X_smooth _))
  have hy : ContDiff ℝ ∞ y := D.contDiff.comp (J.toContinuousLinearMap.contDiff.comp (Y_smooth _))
  let f := fun q : Pair => K (q.1,P,x q.2,y q.2)
  let A := fun q : Pair => B (q.1,P,x q.2,x q.2)*B (q.1,P,y q.2,y q.2)-B (q.1,P,x q.2,y q.2)^2
  have hA : ContDiff ℝ ∞ A := by dsimp only [A]; fun_prop
  have hf : ContDiff ℝ ∞ f := by dsimp only [f]; fun_prop
  have hA' (q : Pair) : A q=areaSq (g q.1) (plane S h q.2) :=
    congrArg₂ Sub.sub (congrArg₂ Mul.mul (hval _ _ _).2 (hval _ _ _).2) (congrArg (fun r : ℝ => r^2) (hval _ _ _).2)
  have hf' (q : Pair) : f q=curvatureNumerator (g q.1) p (J (X h q.2)) (J (Y h q.2)) :=
    (hval _ _ _).1
  have harea : fixedArea g S h=fun q => 4*A q := funext (fun q => congrArg (4*·) (hA' q).symm)
  have hsec : fixedSec g S h=f/A := funext fun q => congrArg₂ HDiv.hDiv (hf' q).symm (hA' q).symm
  rw [harea,hsec]
  exact ⟨contDiff_const.mul hA,hf.div hA (fun q => (hA' q).trans_ne (areaSq_pos _ _).ne')⟩

theorem fixedArea_origin {t a b : ℝ} (ht : 0<t) (h : a^2+b^2=1) (S : Orthogonal) {g : ℝ → TotalMetric}
    (hbg : ∀ p X Y, (g 0).inner p X Y=(Cheeger.totalMetric ht).inner p X Y) :
    fixedArea g S h 0=1/(1+2*t) := by
  let p := center h
  let P := P₀ a b
  have hx : Cheeger.ambientD p (X h 0)=angular P Perturbation.ez 1 0 := by
    rw [X,ambientD_center]
    ext i <;> fin_cases i <;> simp [Certificate.CheegerCurvature.embed,angular,P,Certificate.CheegerCurvature.center,Perturbation.ez,crossProduct]
  have hy : Cheeger.ambientD p (Y h 0)=angular P Perturbation.ez 0 1 := by
    rw [Y,ambientD_center]
    ext i <;> fin_cases i <;> simp [Certificate.CheegerCurvature.embed,angular,P,Certificate.CheegerCurvature.center,Perturbation.ez,crossProduct]
  have he (X Y : E₄) : (g 0).inner (totalMap S p) (tangentChange S p X) (tangentChange S p Y)=
      metric P ht (Cheeger.ambientD p X) (Cheeger.ambientD p Y) := by
    rw [hbg,Cheeger.totalMetric_inner]
    simp only [Cheeger.totalPair,ambient_totalMap,ambientD_orthogonal,metric_orthogonal]; rfl
  let X₀ := X h 0
  let Y₀ := Y h 0
  let J := tangentChange S p
  change 4*((g 0).inner (totalMap S p) (J X₀) (J X₀) * (g 0).inner (totalMap S p) (J Y₀) (J Y₀) -
    ((g 0).inner (totalMap S p) (J X₀) (J Y₀))^2)=_
  rw [he X₀ X₀,he Y₀ Y₀,he X₀ Y₀]
  dsimp only [X₀,Y₀]
  rw [hx,hy]
  dsimp only [P]
  rw [angular_metric (center_equatorial h) ht,angular_metric (center_equatorial h) ht,angular_metric (center_equatorial h) ht]
  field_simp [show 1+2*t≠0 by positivity]
  ring

end Petersen.FixedLatitude
