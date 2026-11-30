import Petersen.HorizontalAxis
import Petersen.DiagonalAxisCovariance
import Petersen.ReflectionCDCurvature
import Petersen.CompactSliceCoverage

/-! # Simultaneous longitude rotation and the horizontal perturbation axis -/

noncomputable section
open Matrix Real
open scoped Matrix
namespace Petersen.HorizontalAxis
open Background Perturbation MetricFamily BackgroundCurvature
local notation "T" => Background.Total

/-- The physical rotation through a longitude about the north pole. -/
def longitudeAxes (θ : ℝ) : LatitudeSlice.Axes :=
  ⟨![cos θ,sin θ,0],ez,by simp [lengthSq]; nlinarith only [sin_sq_add_cos_sq θ],
    by norm_num [lengthSq,ez],by simp [ez]⟩

abbrev longitude (θ : ℝ) := (longitudeAxes θ).rotation
abbrev rotate (θ : ℝ) := ambientMap (longitude θ)
abbrev both (θ : ℝ) := ambientTotal (longitude θ)

theorem rotate_apply (θ : ℝ) (v : Vec) :
    rotate θ v=![cos θ*v 0 - sin θ*v 1,sin θ*v 0+cos θ*v 1,v 2] := by
  rw [(longitudeAxes θ).ambient_rotation]
  ext i
  fin_cases i <;> simp [LatitudeSlice.Axes.linear,LatitudeSlice.Axes.a,longitudeAxes,ez,crossProduct] <;> ring

theorem rotate_ez (θ : ℝ) : rotate θ ez=ez := by simp [rotate_apply,ez]
theorem rotate_ex (θ : ℝ) : rotate θ ex=![cos θ,sin θ,0] := by simp [rotate_apply,ex]
theorem rotate_inverse (θ : ℝ) (x : Vec) : rotate θ (rotate (-θ) x)=x := by
  ext i
  fin_cases i <;> simp [rotate_apply]
  · linear_combination (x 0)*(sin_sq_add_cos_sq θ)
  · linear_combination (x 1)*(sin_sq_add_cos_sq θ)

private theorem both_pair (θ : ℝ) (x y : Vec) : both θ (x,y)=(rotate θ x,rotate θ y) := rfl

private theorem rotate_cross (θ : ℝ) (x y : Vec) : rotate θ (x ⨯₃ y)=rotate θ x ⨯₃ rotate θ y := by
  simp only [(longitudeAxes θ).ambient_rotation,(longitudeAxes θ).preserves_cross]

private theorem move_rotation (θ : ℝ) (p : T) (w : Vec) : rotation (both θ p) (rotate θ w)=both θ (rotation p w) :=
  Prod.ext (rotate_cross θ w p.1).symm (rotate_cross θ w p.2).symm

private theorem move_vertical (θ : ℝ) (p : T) : V (both θ p) ez=both θ (V p ez) := by
  apply Prod.ext
  · exact (map_zero (rotate θ)).symm
  · simpa only [rotate_ez] using (rotate_cross θ ez p.2).symm

private theorem move_base (θ t c q : ℝ) (p x y : Vec) :
    base (rotate θ p) t c q (rotate θ x) (rotate θ y)=base p t c q x y := by
  have he : ez ⨯₃ rotate θ p=rotate θ (ez ⨯₃ p) := (rotate_ez θ ▸ rotate_cross θ ez p).symm
  simp only [base,baseRound,he,ambientMap_dot]

/-- Simultaneous rotation of both sphere factors and the horizontal
perturbation axis preserves every prescribed coefficient, at every time. -/
theorem prescribed_rotate (θ : ℝ) (p : T) {t : ℝ} (ht : 0<t) (c : ℝ) (w : Vec) (q : ℝ) (X Y : T) :
    prescribed (both θ p) ht c (rotate θ w) q (both θ X) (both θ Y)=prescribed p ht c w q X Y := by
  have hz : rotation (both θ p) ez=both θ (rotation p ez) := by simpa only [rotate_ez] using move_rotation θ p ez
  have hf (W X : T) : flat (both θ p) ht (both θ W) (both θ X)=flat p ht W X :=
    metric_orthogonal (longitude θ) ht _ _ _
  simp only [prescribed,first,second,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,sym_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply,Cheeger.ambientForm_apply ht,hz,move_rotation,move_vertical,hf,metric_orthogonal]

private theorem form_split (p : T) {t : ℝ} (ht : 0<t) (c : ℝ) (w : Vec) (q : ℝ) (X Y : T) :
    form p ht c w q X Y = DiagonalAxes.assemble p.2 t (prescribed p ht c w q) X Y +
      base p.1 t c q X.1 Y.1 - Schur.pair (Antipodal.abBase t) X.1 Y.1 := by
  have hadd (A B : Block₃) (u v : Vec) : Schur.pair (A+B) u v=Schur.pair A u v+Schur.pair B u v := by
    simp only [Schur.pair,add_mulVec,dotProduct_add]
  have hbase : Schur.pair (baseTensor t c q p.1).toMatrix' X.1 Y.1=base p.1 t c q X.1 Y.1 := by
    rw [Schur.pair,←Matrix.toBilin'_apply',Matrix.toBilin'_toMatrix',baseTensor_apply]
  simp only [form,DiagonalAxes.assemble,blockCLM_apply,Schur.blockForm,Schur.upperBlock,hadd,hbase]
  ring

/-- Finite covariance of the full Schur metric, including its nonlinear
horizontal block. The relative angle is unchanged under this rotation. -/
theorem form_rotate (θ : ℝ) (p : T) {t : ℝ} (ht : 0<t) (c : ℝ) (w : Vec) (q : ℝ) (X Y : T) :
    form (both θ p) ht c (rotate θ w) q (both θ X) (both θ Y)=form p ht c w q X Y := by
  let L := (rotate θ).toLinearMap
  have h := DiagonalAxes.assemble_orthogonal L (ambientMap_dot (longitude θ)) p.2 t
    (prescribed (both θ p) ht c (rotate θ w) q) (prescribed p ht c w q) (prescribed_rotate θ p ht c w q) X Y
  rw [form_split,form_split]
  change DiagonalAxes.assemble (L p.2) t _ (L.prodMap L X) (L.prodMap L Y) +
    base (rotate θ p.1) t c q (rotate θ X.1) (rotate θ Y.1) -
    Schur.pair (Antipodal.abBase t) (rotate θ X.1) (rotate θ Y.1) = _
  rw [h,move_base,DiagonalAxes.base_pair,DiagonalAxes.base_pair,ambientMap_dot]

end Petersen.HorizontalAxis
