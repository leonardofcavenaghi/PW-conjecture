import Petersen.DiagonalAxisGrowth
import Petersen.IntrinsicDiagonalChart
import Petersen.FixedLatitudeCoordinates

/-! # The manuscript's angular numerator in intrinsic fixed-base coordinates -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation MetricFamily Matrix Antipodal AngularChart FlatCoordinates Filter Topology Metric
open BackgroundCurvature Certificate.BackgroundJets
open scoped Matrix ContDiff Manifold
local notation "T" => Background.Total
local notation "Coords" => Certificate.Vec
local notation "P₀" => Certificate.CheegerCurvature.center

def angularTilt : Coords ≃L[ℝ] E₄ :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z=> (WithLp.toLp 2 ![z 0+z 2,z 1+z 3],WithLp.toLp 2 ![-z 0+z 2,-z 1+z 3])
    invFun := fun v=>![(v.1 0-v.2 0)/2,(v.1 1-v.2 1)/2,(v.1 0+v.2 0)/2,(v.1 1+v.2 1)/2]
    left_inv := by intro z; funext i; fin_cases i <;> simp <;> ring
    right_inv := by intro v; apply Prod.ext <;> ext i <;> fin_cases i <;> simp <;> ring
    map_add' := by intro a b; apply Prod.ext <;> ext i <;> fin_cases i <;> simp [PiLp.add_apply] <;> ring
    map_smul' := by intro a b; apply Prod.ext <;> ext i <;> fin_cases i <;> simp [PiLp.smul_apply] <;> ring }

theorem rotated_equatorial (F : Background.LatitudeSlice.Axes) {p : T} {b : Background.Vec} (hp : Equatorial p b) :
    Equatorial (move F.linear p) (F.linear b) := by
  exact ⟨(F.preserves_dot _ _).trans hp.axis_unit,(F.preserves_dot _ _).trans hp.first_unit,(F.preserves_dot _ _).trans hp.second_unit,
    (F.preserves_dot _ _).trans hp.first_perp,(F.preserves_dot _ _).trans hp.second_perp⟩

/-- The angular chart in the paper's frame has determinant two relative
to the two single-longitude directions of the fixed-base plane chart. -/
theorem angularGraph_eq_four_numerator {c s : ℝ} (h : c^2+s^2=1) (F : Background.LatitudeSlice.Axes)
    (g : TotalMetric) (v : Coords) :
    let hp := rotated_equatorial F (center_equatorial h)
    let k := FixedLatitude.plane F.rotation h v
    coordinateCurvature (paramTensor g (sphereParam hp)) 0
      (longitudeX,(angularTilt v).1) (longitudeY,(angularTilt v).2)=4*curvatureNumerator g k.p k.X k.Y := by
  let P := move F.linear (P₀ c s)
  let b := F.linear ez
  let hp : Equatorial P b := rotated_equatorial F (center_equatorial h)
  let ρ := sphereParam hp
  let k := totalMap F.rotation (BackgroundCurvature.center h)
  let D : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel ρ 0
  have hP : Cheeger.ambientPoint (ρ 0)=P := (sphereParam_ambient hp 0).trans (param_zero _ _)
  have hmove (X : T) : move F.linear X=ambientTotal F.rotation X := Prod.ext (F.ambient_rotation _).symm (F.ambient_rotation _).symm
  have h₀ : ρ 0=k := by
    have he : Cheeger.ambientPoint (ρ 0)=Cheeger.ambientPoint k := by
      rw [hP,show P=ambientTotal F.rotation (P₀ c s) from hmove _,show k=totalMap _ _ from rfl,ambient_totalMap]
      rfl
    exact Prod.ext (Subtype.ext (Cheeger.coords.injective (congrArg Prod.fst he)))
      (Subtype.ext (Cheeger.coords.injective (congrArg Prod.snd he)))
  have hD (U V : E₂) : D (U,V)=rotatedChart F.rotation h (vector ![U 0,V 0,U 1,V 1]) := by
    apply Cheeger.ambientD_injective k
    have hlu : Cheeger.ambientD k (D (U,V))=fderiv ℝ (AngularChart.param P b) 0 (U,V) := by
      rw [←h₀]; exact sphereParam_differential hp 0 _
    rw [hlu,show fderiv ℝ (AngularChart.param P b) 0 (U,V)=_ from rotate_deriv F (P₀ c s) ez 0 (U,V),angular_deriv_center h,hmove]
    change _=Cheeger.ambientD _ (tangentChange F.rotation (BackgroundCurvature.center h) (chartChange h (vector _)))
    rw [ambientD_orthogonal,ambientD_center]
  let A : Coords := ![1,v 0,0,v 1]
  let B : Coords := ![0,v 2,1,v 3]
  let J := rotatedChart F.rotation h
  have hu : D (longitudeX,(angularTilt v).1)= (1:ℝ) • J (vector A)+(1:ℝ) • J (vector B) := by
    rw [hD,one_smul,one_smul,←map_add,←vector_add]
    apply congrArg J; apply congrArg vector
    funext i; fin_cases i <;> simp [A,B,longitudeX,angularTilt]
  have hv : D (longitudeY,(angularTilt v).2)=(-1:ℝ) • J (vector A)+(1:ℝ) • J (vector B) := by
    have hneg : (-1:ℝ) • vector A=vector ((-1:ℝ) • A) := by simp [vector,Finset.smul_sum,smul_smul]
    rw [hD,one_smul,←map_smul,hneg,←map_add,←vector_add]
    apply congrArg J; apply congrArg vector
    funext i; fin_cases i <;> simp [A,B,longitudeY,angularTilt]
  change coordinateCurvature _ 0 _ _=_
  rw [intrinsic_in_param _ (sphereParam_smooth hp) 0 (sphereParam_regular hp 0)]
  change curvatureNumerator g (ρ 0) (D _) (D _)=_
  rw [h₀,hu,hv,curvatureNumerator_frame_change g k (J (vector A)) (J (vector B)) 1 1 (-1) 1]
  norm_num [FixedLatitude.plane,FixedLatitude.X,FixedLatitude.Y,rotatedChart,k,J,A,B]


/-- Multiplication by the squared area of the manuscript frame recovers
its angular graph from the sectional curvature of the same plane. -/
theorem angularGraph_eq_area_sectional {c s : ℝ} (h : c^2+s^2=1) (F : Background.LatitudeSlice.Axes)
    (g : TotalMetric) (v : Coords) :
    let hp := rotated_equatorial F (center_equatorial h)
    let k := FixedLatitude.plane F.rotation h v
    coordinateCurvature (paramTensor g (sphereParam hp)) 0 (longitudeX,(angularTilt v).1)
      (longitudeY,(angularTilt v).2)=(4*areaSq g k)*sectional g k := by
  dsimp only
  rw [angularGraph_eq_four_numerator h F g v]
  let k := FixedLatitude.plane F.rotation h v
  change 4*curvatureNumerator g k.p k.X k.Y=4*areaSq g k*(curvatureNumerator g k.p k.X k.Y/areaSq g k)
  field_simp [(areaSq_pos g k).ne']

end Petersen.DiagonalAxes
