import Petersen.DiagonalAxisPolarization
import Petersen.LatitudeRotation
import Petersen.AntipodalMixedMean

/-! # Rotation of normalized independent-axis tests to their relative phase -/

noncomputable section
namespace Petersen.DiagonalAxes
open Background Perturbation Matrix Antipodal AngularChart FlatCoordinates RotationExpansion
open scoped Matrix ContDiff
local notation "T" => Background.Total
local notation "Frame" => Background.LatitudeSlice.Axes

def move (L : Vec →ₗ[ℝ] Vec) (X : T) : T := L.prodMap L X

private theorem prescribed_rotate (F : Frame) (p X Y : T) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) :
    prescribed (move F.linear p) ht (move F.linear W) q (move F.linear X) (move F.linear Y)=prescribed p ht W q X Y := by
  let L := F.linear
  have hM (x y : T) : metric (move L p) ht (move L x) (move L y)=metric p ht x y :=
    metric_diagonal L.toContinuousLinearMap F.preserves_dot p x y ht
  have hK (w : Vec) : rotation (move L p) (L w)=move L (rotation p w) :=
    Prod.ext (F.preserves_cross w p.1).symm (F.preserves_cross w p.2).symm
  have hV (w : Vec) : V (move L p) (L w)=move L (V p w) :=
    Prod.ext (map_zero L).symm (F.preserves_cross w p.2).symm
  have hJ (w : Vec) : J (move L p) (L w)=move L (J p w) := by
    apply Prod.ext (F.preserves_cross w p.1).symm
    change -(L w ⨯₃ L p.2)=L (-(w ⨯₃ p.2))
    rw [map_neg,F.preserves_cross]
  have hf (a c : T) : flat (move L p) ht (move L a) (move L c)=flat p ht a c := hM a c
  have h₁ : (move L p).1+(move L p).2=L (p.1+p.2) := (map_add L _ _).symm
  have h₂ : (move L p).2-(move L p).1=L (p.2-p.1) := (map_sub L _ _).symm
  have hd : (move L p).1 ⬝ᵥ (move L p).2=p.1 ⬝ᵥ p.2 := F.preserves_dot _ _
  change prescribed (move L p) ht (L W.1,L W.2) q (move L X) (move L Y)=_
  simp only [prescribed_apply,tensorAWith,tensorBWith,sym_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    hM,h₁,h₂,hd,hK,hV,hJ,hf]

theorem form_rotate (F : Frame) (p X Y : T) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) :
    form (move F.linear p) ht (move F.linear W) q (move F.linear X) (move F.linear Y)=form p ht W q X Y :=
  assemble_orthogonal F.linear F.preserves_dot p.2 t _ _ (fun u v=>prescribed_rotate F p u v ht W q) X Y

theorem param_rotate (F : Frame) (p : T) (b : Vec) (x : E₄) :
    param (move F.linear p) (F.linear b) x=move F.linear (param p b x) := by
  apply Prod.ext <;> change sphereVector _ _ _ _=F.linear (sphereVector _ _ _ _) <;>
    simp only [sphereVector,circle,map_add,map_smul,F.preserves_cross,move,LinearMap.prodMap_apply]

theorem rotate_deriv (F : Frame) (p : T) (b : Vec) (x u : E₄) :
    fderiv ℝ (param (move F.linear p) (F.linear b)) x u=move F.linear (fderiv ℝ (param p b) x u) := by
  let R := (F.linear.prodMap F.linear).toContinuousLinearMap
  have he : param (move F.linear p) (F.linear b)=R ∘ param p b := funext (param_rotate F p b)
  rw [he,fderiv_comp x R.differentiableAt ((param_smooth _ _).differentiable (by simp) _),R.fderiv]
  rfl

theorem field_rotate (F : Frame) (p : T) (b : Vec) {t : ℝ} (ht : 0<t) (W : Axes) (q : ℝ) :
    field (move F.linear p) (F.linear b) ht (move F.linear W) q=field p b ht W q := by
  funext x
  apply ContinuousLinearMap.ext; intro a; apply ContinuousLinearMap.ext; intro c
  simp only [field,ContinuousLinearMap.bilinearComp_apply,param_rotate,rotate_deriv,form_rotate]

theorem normalized_rotate (F : Frame) (p : T) (b : Vec) {t : ℝ} (ht : 0<t) (r A B : ℝ) :
    normalizedSecond (move F.linear p) (F.linear b) ht r A B=normalizedSecond p b ht r A B := by
  have he : (A • F.linear b,B • F.linear b)=move F.linear (A • b,B • b) := Prod.ext (map_smul _ _ _).symm (map_smul _ _ _).symm
  have hh : minimum (move F.linear p) (F.linear b) ht (move F.linear (A • b,B • b)) r=minimum p b ht (A • b,B • b) r := by
    funext q
    unfold minimum
    have hg : graph (move F.linear p) (F.linear b) ht (move F.linear (A • b,B • b)) q=graph p b ht (A • b,B • b) q := by
      rw [graph,graph,field_rotate]
    rw [hg]
  rw [normalizedSecond,normalizedSecond,secondMinimum,secondMinimum,he,hh]

theorem phase_of_unit (x y : ℝ) (h : x^2+y^2=1) :
    ∃ δ : ℝ, Real.cos δ=x ∧ -Real.sin δ=y := by
  have hx₁ : -1≤x := by nlinarith [sq_nonneg y]
  have hx₂ : x≤1 := by nlinarith [sq_nonneg y]
  have hc := Real.cos_arccos hx₁ hx₂
  have hs := Real.sin_sq_add_cos_sq (Real.arccos x)
  rw [hc] at hs
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg x) (Real.arccos_le_pi x)
  rcases le_or_gt y 0 with hy | hy
  · refine ⟨Real.arccos x,hc,?_⟩
    nlinarith [sq_nonneg (Real.sin (Real.arccos x)+y)]
  · refine ⟨-Real.arccos x,by simpa only [Real.cos_neg] using hc,?_⟩
    rw [Real.sin_neg,neg_neg]
    nlinarith

/-- The ambient torus pair is the rotation of the canonical pair at its
oriented relative phase. The dot product is the cosine of that phase. -/
theorem exists_phase {p : T} {b : Vec} (hp : Equatorial p b) : ∃ (F : Frame) (δ : ℝ),
    move F.linear (phasePair δ)=p ∧ F.linear ez=b ∧ Real.cos δ=p.1 ⬝ᵥ p.2 := by
  let F : Frame := ⟨p.2,b,hp.second_unit,hp.axis_unit,hp.second_perp⟩
  have he : F.linear ex=p.2 := by simp [F,Background.LatitudeSlice.Axes.linear,ex]
  have hz : F.linear ez=b := by simp [F,Background.LatitudeSlice.Axes.linear,ez]
  obtain ⟨x,hx⟩ := F.linear_bijective.surjective p.1
  have hx₂ : x 2=0 := by
    have h:=F.preserves_dot x ez
    rw [hx,hz,hp.first_perp] at h
    simpa [dotProduct,Fin.sum_univ_three,ez] using h.symm
  have hunit:=F.preserves_dot x x
  rw [hx,hp.first_unit] at hunit
  have hu : x 0^2+x 1^2=1 := by simpa [dotProduct,Fin.sum_univ_three,sq,hx₂] using hunit.symm
  obtain ⟨δ,hc,hs⟩:=phase_of_unit (x 0) (x 1) hu
  have hvec : (phasePair δ).1=x := by ext i; fin_cases i <;> simp [phasePair,hc,hs,hx₂]
  refine ⟨F,δ,Prod.ext ((congrArg F.linear hvec).trans hx) he,hz,?_⟩
  rw [hc,←hx,←he,F.preserves_dot]
  simp [dotProduct,Fin.sum_univ_three,ex]

theorem normalized_canonical (δ : ℝ) {t : ℝ} (ht : 0<t) (r A B : ℝ) :
    normalizedSecond (phasePair δ) ez ht r A B=phaseQuadratic ht A B r δ := by
  have he : minimum (phasePair δ) ez ht (A • ez,B • ez) r=graphMinimum (phasePair δ) ht ez A B r := by
    funext q
    have hf : field (phasePair δ) ez ht (A • ez,B • ez) q=abChartField (phasePair δ) ht ez A B q := by
      funext x; simp only [field,abChartField,common_axis]
    have hg : graph (phasePair δ) ez ht (A • ez,B • ez) q=abGraph (phasePair δ) ht ez A B q := by
      rw [graph,hf]; rfl
    rw [minimum,graphMinimum,hg]
  rw [normalizedSecond,secondMinimum,phaseQuadratic,he]

theorem normalized_eq_phase {p : T} {b : Vec} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) :
    ∃ δ : ℝ,Real.cos δ=p.1 ⬝ᵥ p.2 ∧ ∀ r A B,normalizedSecond p b ht r A B=phaseQuadratic ht A B r δ := by
  obtain ⟨F,δ,hp',hb',hδ⟩:=exists_phase hp
  refine ⟨δ,hδ,fun r A B=>?_⟩
  have h:=normalized_rotate F (phasePair δ) ez ht r A B
  rw [hp',hb'] at h
  rw [h]
  exact normalized_canonical δ ht r A B

end Petersen.DiagonalAxes
