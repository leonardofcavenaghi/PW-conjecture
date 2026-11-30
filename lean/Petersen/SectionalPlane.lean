import Petersen.BackgroundCurvatureComponents

/-! # Sectional curvature is independent of the spanning pair -/

noncomputable section
namespace Petersen
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100
set_option maxHeartbeats 1200000
open BackgroundCurvature SphereChart FlatCoordinates
open scoped ContDiff Matrix

private theorem alternating_frame_change (T : Four) (X Y : E₄) (a b c d : ℝ) :
    alternatingPart T (a • X+b • Y) (c • X+d • Y) (a • X+b • Y) (c • X+d • Y) =
      (a*d-b*c)^2*alternatingPart T X Y X Y := by
  simp [alternatingPart,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
  ring

/-- The curvature numerator changes by the square of the frame determinant. -/
theorem curvatureNumerator_frame_change (g : TotalMetric) (p : Total) (X Y : E₄) (a b c d : ℝ) :
    curvatureNumerator g p (a • X+b • Y) (c • X+d • Y) = (a*d-b*c)^2*curvatureNumerator g p X Y := by
  let G := chartField g p
  have hsym (q x y : E₄) : G q x y = G q y x := by
    exact g.symm _ _ _
  have h (x y : E₄) : curvatureNumerator g p x y =
      alternatingPart (curvatureFour (fderiv ℝ G 0) (fderiv ℝ (fderiv ℝ G) 0) (metricMatrix (tensor G) 0)⁻¹)
        x y x y := by
    rw [curvatureNumerator,center_eq_zero]
    exact jet_curvature (chartField_smooth g p) hsym x y
  rw [h,h,alternating_frame_change]

private theorem area_frame_change (g : TotalMetric) (p : Total) (X Y : E₄) (a b c d : ℝ) :
    let F := g.inner p
    let U := a • X+b • Y
    let V := c • X+d • Y
    F U U*F V V-(F U V)^2=(a*d-b*c)^2*(F X X*F Y Y-(F X Y)^2) := by
  let G : E₄ →L[ℝ] E₄ →L[ℝ] ℝ := g.inner p
  change G (a • X+b • Y) (a • X+b • Y) * G (c • X+d • Y) (c • X+d • Y) -
    (G (a • X+b • Y) (c • X+d • Y))^2 = (a*d-b*c)^2 * (G X X * G Y Y - (G X Y)^2)
  have hs : G Y X = G X Y := g.symm p Y X
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,hs]
  ring

/-- Equal tangent planes at one point have exactly equal sectional curvature
for every smooth metric. -/
theorem sectional_eq_of_span (g : TotalMetric) (v w : PlaneFrame) (hp : v.p=w.p)
    (hs : Submodule.span ℝ {v.X,v.Y}=Submodule.span ℝ {w.X,w.Y}) : sectional g v=sectional g w := by
  obtain ⟨p,X,Y,hi⟩ := v
  obtain ⟨q,U,V,hj⟩ := w
  dsimp only at hp hs ⊢
  subst q
  have hU : U ∈ Submodule.span ℝ {X,Y} := hs ▸ Submodule.subset_span (by simp)
  have hV : V ∈ Submodule.span ℝ {X,Y} := hs ▸ Submodule.subset_span (by simp)
  obtain ⟨a,b,he⟩ := Submodule.mem_span_pair.mp hU
  obtain ⟨c,d,hf⟩ := Submodule.mem_span_pair.mp hV
  subst U; subst V
  let D := a*d-b*c
  have ha := area_frame_change g p X Y a b c d
  let v : PlaneFrame := ⟨p,X,Y,hi⟩
  let w : PlaneFrame := ⟨p,a • X+b • Y,c • X+d • Y,hj⟩
  change areaSq g w = D^2*areaSq g v at ha
  have hD : D^2≠0 := by
    intro hz
    rw [hz,zero_mul] at ha
    exact (areaSq_pos g w).ne' ha
  change curvatureNumerator g p X Y / areaSq g v = curvatureNumerator g p _ _ / areaSq g w
  rw [curvatureNumerator_frame_change,ha]
  exact (mul_div_mul_left _ _ hD).symm

end Petersen
