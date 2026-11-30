import Petersen.BackgroundCurvatureTransport

/-! # Pointwise intrinsic lower bound and kernel of the Cheeger curvature -/

noncomputable section
namespace Petersen.BackgroundCurvature
open Manifold Matrix SphereChart
open scoped Matrix EuclideanSpace ContDiff
open Certificate Certificate.BackgroundJets

private theorem column_origin (c s : ℝ) (i : Index) :
    coordinateColumns (sample 1 0 0 0 0) (sample c s 0 0 0) i =
      CheegerCurvature.embed c s (basisDir i) := by
  have hu (a b : ℝ) : (sample a b 0 0 0).dU = ![-b,a,0] := by
    ext k; simp [sample,(chart_derivative ..).deriv]
  have hv (a b : ℝ) : (sample a b 0 0 0).dV = ![0,0,1] := by
    ext k; simp [sample,(chart_derivative ..).deriv]
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [coordinateColumns,hu,hv,CheegerCurvature.embed,basisDir]

theorem ambientD_center {c s : ℝ} (h : c^2+s^2=1) (x : Coords) :
    Cheeger.ambientD (center h) (chartChange h (vector x)) = CheegerCurvature.embed c s x := by
  have hb (i : Index) : Cheeger.ambientD (center h) (chartChange h (axis i)) =
      CheegerCurvature.embed c s (basisDir i) := by
    have he := param_column h (0:Coords) i 0
    dsimp only at he
    rw [zero_smul] at he
    change Cheeger.ambientD (radialParam (center h) (chartChange h 0))
      (mfderiv 𝓘(ℝ,E₄) totalModel (radialParam (center h) ∘ chartChange h) 0 (axis i)) = _ at he
    rw [radialParam_framed_derivative,map_zero,radialParam_zero] at he
    exact he.trans (column_origin c s i)
  let D : E₄ →L[ℝ] Background.Total := (Cheeger.ambientD (center h)).comp (chartChange h).toContinuousLinearMap
  change D (∑ i, x i • axis i) = _
  rw [map_sum]
  simp only [map_smul,show ∀ i, D (axis i) = CheegerCurvature.embed c s (basisDir i) from hb]
  ext i <;> fin_cases i <;> simp [Fin.sum_univ_succ,CheegerCurvature.embed,basisDir] <;> ring

theorem vector_surjective : Function.Surjective vector := by
  intro v
  refine ⟨![v.1 0,v.1 1,v.2 0,v.2 1],?_⟩
  rw [vector_eq]
  ext i <;> fin_cases i <;> rfl

/-- Round tangent vector corresponding to the covector obtained by inverting
the half-cometric on an actual tangent direction. -/
def flatVector (p : Petersen.Total) (v : E₄) : Background.Total :=
  (Background.cometricEquiv (Cheeger.ambientPoint p) (t:=1) (by norm_num)).symm (Cheeger.ambientD p v)

theorem flatVector_center {c s : ℝ} (h : c^2+s^2=1) (x : Coords) :
    flatVector (center h) (chartChange h (vector x)) = CheegerCurvature.embed c s (CheegerCurvature.flat c x) := by
  rw [flatVector,ambientD_center]
  apply (LinearEquiv.symm_apply_eq _).mpr
  exact (CheegerCurvature.flat_cometric h x).symm

theorem bracketEnergy_orthogonal (R : Orthogonal) (p x y : Background.Total) (r : ℝ) :
    Background.bracketEnergy (ambientTotal R p) (ambientTotal R x) (ambientTotal R y) r =
      Background.bracketEnergy p x y r := by
  let A := ambientMap R
  have hd (u v : Background.Vec) : A u ⬝ᵥ A v = u ⬝ᵥ v := ambientMap_dot R u v
  have hcross (u v w z : Background.Vec) : (A u ⨯₃ A v) ⬝ᵥ (A w ⨯₃ A z) =
      (u ⨯₃ v) ⬝ᵥ (w ⨯₃ z) := by simp only [cross_dot_cross,hd]
  have hm (v w : Background.Total) : Background.momentum (ambientTotal R p) (ambientTotal R v) ⬝ᵥ
      Background.momentum (ambientTotal R p) (ambientTotal R w) = Background.momentum p v ⬝ᵥ Background.momentum p w := by
    change (A p.1 ⨯₃ A v.1 + A p.2 ⨯₃ A v.2) ⬝ᵥ (A p.1 ⨯₃ A w.1 + A p.2 ⨯₃ A w.2) =
      (p.1 ⨯₃ v.1 + p.2 ⨯₃ v.2) ⬝ᵥ (p.1 ⨯₃ w.1 + p.2 ⨯₃ w.2)
    simp only [add_dotProduct,dotProduct_add,hcross]
  unfold Background.bracketEnergy
  change (A x.1 ⨯₃ A y.1) ⬝ᵥ (A x.1 ⨯₃ A y.1) + (A x.2 ⨯₃ A y.2) ⬝ᵥ (A x.2 ⨯₃ A y.2) + _ = _
  simp only [hcross,cross_dot_cross,hm]

theorem cometricHalf_orthogonal (R : Orthogonal) (p v : Background.Total) (t : ℝ) :
    Background.cometricHalf (ambientTotal R p) t (ambientTotal R v) =
      ambientTotal R (Background.cometricHalf p t v) := by
  let A := ambientMap R
  have h (z : Background.Vec) : ((A p.1 ⨯₃ A v.1)+(A p.2 ⨯₃ A v.2)) ⨯₃ A z =
      A (((p.1 ⨯₃ v.1)+(p.2 ⨯₃ v.2)) ⨯₃ z) := by
    simp [LinearMap.add_apply,cross_cross_eq_smul_sub_smul,A,ambientMap_dot]
  apply Prod.ext
  · change A v.1+t • (((A p.1 ⨯₃ A v.1)+(A p.2 ⨯₃ A v.2)) ⨯₃ A p.1) = A (v.1+t • _)
    rw [h,A.map_add,A.map_smul]; rfl
  · change A v.2+t • (((A p.1 ⨯₃ A v.1)+(A p.2 ⨯₃ A v.2)) ⨯₃ A p.2) = A (v.2+t • _)
    rw [h,A.map_add,A.map_smul]; rfl

theorem flatVector_orthogonal (R : Orthogonal) (p : Petersen.Total) (v : E₄) :
    flatVector (totalMap R p) (tangentChange R p v) = ambientTotal R (flatVector p v) := by
  simp only [flatVector,ambient_totalMap,ambientD_orthogonal]
  apply (LinearEquiv.symm_apply_eq _).mpr
  rw [Background.cometricEquiv_apply,cometricHalf_orthogonal,← Background.cometricEquiv_apply _ (by norm_num : (0:ℝ)<1),
    LinearEquiv.apply_symm_apply]

/-- The pointwise bound and the exact zero criterion for the actual global
curvature numerator of the background metric. -/
theorem intrinsic_bracketEnergy (p : Petersen.Total) (X Y : E₄) :
    let E := Background.bracketEnergy (Cheeger.ambientPoint p) (flatVector p X) (flatVector p Y) (1/4)
    let K := curvatureNumerator (Cheeger.totalMetric (t:=1) (by norm_num)) p X Y
    E/2 ≤ K ∧ (K=0 ↔ E=0) := by
  obtain ⟨c,s,h,R,rfl⟩ := standard_center_orbit p
  obtain ⟨V,rfl⟩ := (tangentChange R (center h)).surjective X
  obtain ⟨W,rfl⟩ := (tangentChange R (center h)).surjective Y
  obtain ⟨v,rfl⟩ := (chartChange h).surjective V
  obtain ⟨w,rfl⟩ := (chartChange h).surjective W
  obtain ⟨x,rfl⟩ := vector_surjective v
  obtain ⟨y,rfl⟩ := vector_surjective w
  simp only [ambient_totalMap,flatVector_orthogonal,bracketEnergy_orthogonal,
    intrinsic_orthogonal,intrinsic_eq_chartNumerator h,flatVector_center]
  exact ⟨CheegerCurvature.bracketEnergy_le_chartNumerator h x y,CheegerCurvature.chartNumerator_zero_iff h x y⟩

theorem flatVector_tangent (p : Petersen.Total) (X : E₄) :
    Background.tangent (Cheeger.ambientPoint p) (flatVector p X) :=
  (Background.tangent_flat_iff _ _ _).mpr (Cheeger.ambientD_tangent p X)

/-- At every base point, the intrinsic curvature is nonnegative. -/
theorem intrinsic_nonneg (p : Petersen.Total) (X Y : E₄) :
    0 ≤ curvatureNumerator (Cheeger.totalMetric (t:=1) (by norm_num)) p X Y := by
  apply le_trans _ (intrinsic_bracketEnergy p X Y).1
  apply div_nonneg _ (by norm_num)
  unfold Background.bracketEnergy
  exact add_nonneg (add_nonneg (Background.lengthSq_nonneg _) (Background.lengthSq_nonneg _))
    (mul_nonneg (by norm_num) (Background.lengthSq_nonneg _))

/-- An actual tangent two-plane is flat precisely when it is the tangent
plane of one of the products of common equators, in the ambient realization. -/
theorem intrinsic_zero_iff_angular (p : Petersen.Total) (X Y : E₄)
    (hi : LinearIndependent ℝ ![X,Y]) :
    curvatureNumerator (Cheeger.totalMetric (t:=1) (by norm_num)) p X Y = 0 ↔
      ∃ b, Background.Equatorial (Cheeger.ambientPoint p) b ∧
        Submodule.span ℝ {Cheeger.ambientD p X,Cheeger.ambientD p Y} =
          Background.angularPlane (Cheeger.ambientPoint p) b := by
  let S := Background.cometricEquiv (Cheeger.ambientPoint p) (t:=1) (by norm_num)
  let F := S.symm.toLinearMap.comp (Cheeger.ambientD p).toLinearMap
  have hF : Function.Injective F := S.symm.injective.comp (Cheeger.ambientD_injective p)
  have hi' := hi.map' F (LinearMap.ker_eq_bot.mpr hF)
  have he : F ∘ ![X,Y] = ![flatVector p X,flatVector p Y] := by funext i; fin_cases i <;> rfl
  have hiFlat : LinearIndependent ℝ ![flatVector p X,flatVector p Y] :=
    he ▸ (hi' : LinearIndependent ℝ (F ∘ ![X,Y]))
  rw [(intrinsic_bracketEnergy p X Y).2,Background.bracketEnergy_zero_iff_angular _ _ _
    (Cheeger.point_unit p.1) (Cheeger.point_unit p.2) (flatVector_tangent p X) (flatVector_tangent p Y) hiFlat (by norm_num)]
  apply exists_congr
  intro b
  apply and_congr_right
  intro hb
  rw [← (Submodule.map_injective_of_injective S.injective).eq_iff,
    Background.map_cometric_angularPlane hb,Submodule.map_span]
  simp [Set.image_pair,flatVector,S]

/-- Squared base displacement and squared displacement of the orthogonal
projector on unit probes are bounded by the actual curvature numerator. -/
theorem intrinsic_controls_projection (p : Petersen.Total) (X Y : E₄)
    (hx : Background.round (flatVector p X) (flatVector p X) = 1)
    (hy : Background.round (flatVector p Y) (flatVector p Y) = 1)
    (hxy : Background.round (flatVector p X) (flatVector p Y) = 0)
    (hsmall : curvatureNumerator (Cheeger.totalMetric (t:=1) (by norm_num)) p X Y < 1/8) :
    ∃ q u w : Background.Vec, Background.lengthSq q = 1 ∧ Background.lengthSq u = 1 ∧
      Background.lengthSq w = 1 ∧ Cheeger.point p.1 ⬝ᵥ u = 0 ∧ q ⬝ᵥ w = 0 ∧
      Background.bracketEnergy (Cheeger.point p.1,q) (u,0) (0,w) (1/4) = 0 ∧
      ∀ z, Background.round z z = 1 →
        Background.lengthSq (Cheeger.point p.2-q) +
          (Background.projectionForm (flatVector p X) (flatVector p Y) z -
            Background.projectionForm (u,0) (0,w) z)^2 ≤
          8192*curvatureNumerator (Cheeger.totalMetric (t:=1) (by norm_num)) p X Y := by
  have hle := (intrinsic_bracketEnergy p X Y).1
  obtain ⟨q,u,w,hq,hu,hw,hpu,hqw,hz,hd⟩ := Background.close_zero_projection
    (p := Cheeger.ambientPoint p) (Cheeger.point_unit p.1) (Cheeger.point_unit p.2) hx hy hxy
    (flatVector_tangent p X) (flatVector_tangent p Y) (by norm_num : (0:ℝ)<1/4)
    (by linarith only [hle,hsmall])
  refine ⟨q,u,w,hq,hu,hw,hpu,hqw,hz,?_⟩
  intro z hp
  have H := hd z hp
  norm_num at H
  change Background.lengthSq ((Cheeger.ambientPoint p).2-q) + _ ≤ _
  linarith only [H,hle]

end Petersen.BackgroundCurvature
