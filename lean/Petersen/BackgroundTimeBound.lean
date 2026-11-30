import Petersen.BackgroundTimeFormula

/-! # Nonnegativity, angular kernel and quadratic estimates for every Cheeger time -/

noncomputable section
namespace Petersen.BackgroundTime
open Matrix Background
open scoped Matrix

private theorem axisPairAt_nonneg {a : ℝ} (ha : 1<a) (p : Background.Total)
    (hp : p.1 ⬝ᵥ p.1=1) (hq : p.2 ⬝ᵥ p.2=1) (v : Background.Vec) :
    0 ≤ axisPairAt a p v v := by
  have he : axisPairAt a p v v = v ⬝ᵥ (axisEquiv p (time_pos ha)).symm v := by
    rw [axis_inverse ha p hp hq]
    simp [axisPairAt,Certificate.BackgroundJets.axisCorrection,Certificate.BackgroundJets.dot3,
      Matrix.vec3_dotProduct]
  rw [he]
  obtain ⟨u,rfl⟩ := (axisEquiv p (time_pos ha)).surjective v
  rw [LinearEquiv.symm_apply_apply,dotProduct_comm]
  change 0 ≤ u ⬝ᵥ axisOperator p (time a) u
  rw [axis_energy]
  exact add_nonneg (mul_nonneg (inv_nonneg.mpr (time_pos ha).le) (lengthSq_nonneg _))
    (add_nonneg (lengthSq_nonneg _) (lengthSq_nonneg _))

private theorem energy_nonneg (p x y : Background.Total) {r : ℝ} (hr : 0≤r) :
    0 ≤ bracketEnergy p x y r :=
  add_nonneg (add_nonneg (lengthSq_nonneg _) (lengthSq_nonneg _)) (mul_nonneg hr (lengthSq_nonneg _))

/-- The unscaled bracket lower bound and the exact kernel hold globally on
the true tangent bundle for every positive time. -/
theorem intrinsic_bracketEnergy {t : ℝ} (ht : 0<t) (p : Petersen.Total) (X Y : E₄) :
    let E := bracketEnergy (Cheeger.ambientPoint p) (flatVector ht p X) (flatVector ht p Y) (t^3/4)
    let K := curvatureNumerator (Cheeger.totalMetric ht) p X Y
    E/2 ≤ K ∧ (K=0 ↔ E=0) := by
  let U := flatVector ht p X
  let W := flatVector ht p Y
  let P := Cheeger.ambientPoint p
  let a := 1+t⁻¹
  have ha : 1<a := by dsimp [a]; linarith [inv_pos.mpr ht]
  have htime : time a=t := by simp [time,a]
  let v := verticalTerm t P U W
  let E := bracketEnergy P U W (t^3/4)
  have hK : curvatureNumerator (Cheeger.totalMetric ht) p X Y = (E+3*axisPairAt a P v v/4)/2 := by
    rw [intrinsic_eq_ambient_time]
    change ambientNumerator a P U W = _
    simp only [ambientNumerator,htime,E,v]
  change E/2 ≤ _ ∧ (_=0 ↔ E=0)
  rw [hK]
  have hpos := axisPairAt_nonneg ha P (Cheeger.point_unit p.1) (Cheeger.point_unit p.2) v
  have hr : 0<t^3/4 := by positivity
  have hn : 0≤E := energy_nonneg _ _ _ hr.le
  refine ⟨by linarith,fun H => by linarith,?_⟩
  intro he
  have hz := (brackets_on_span_iff P U W).mp ((bracketEnergy_zero_iff P U W hr).mp he)
  have hv : v=0 := by simp [v,verticalTerm,hz.1,hz.2.1,hz.2.2]
  simp [he,hv,axisPairAt,Certificate.BackgroundJets.axisCorrection,Certificate.BackgroundJets.dot3]

theorem intrinsic_nonneg {t : ℝ} (ht : 0<t) (p : Petersen.Total) (X Y : E₄) :
    0 ≤ curvatureNumerator (Cheeger.totalMetric ht) p X Y :=
  le_trans (div_nonneg (energy_nonneg _ _ _ (by positivity)) (by norm_num)) (intrinsic_bracketEnergy ht p X Y).1

theorem flatVector_tangent {t : ℝ} (ht : 0<t) (p : Petersen.Total) (X : E₄) :
    Background.tangent (Cheeger.ambientPoint p) (flatVector ht p X) :=
  (Background.tangent_flat_iff _ _ _).mpr (Cheeger.ambientD_tangent p X)

/-- An actual tangent two-plane is flat precisely when it is the tangent
plane of one of the products of common equators, in the ambient realization. -/
theorem intrinsic_zero_iff_angular {t : ℝ} (ht : 0<t) (p : Petersen.Total) (X Y : E₄)
    (hi : LinearIndependent ℝ ![X,Y]) :
    curvatureNumerator (Cheeger.totalMetric ht) p X Y = 0 ↔
      ∃ b, Background.Equatorial (Cheeger.ambientPoint p) b ∧
        Submodule.span ℝ {Cheeger.ambientD p X,Cheeger.ambientD p Y} =
          Background.angularPlane (Cheeger.ambientPoint p) b := by
  let S := Background.cometricEquiv (Cheeger.ambientPoint p) ht
  let F := S.symm.toLinearMap.comp (Cheeger.ambientD p).toLinearMap
  have hF : Function.Injective F := S.symm.injective.comp (Cheeger.ambientD_injective p)
  have hi' := hi.map' F (LinearMap.ker_eq_bot.mpr hF)
  have he : F ∘ ![X,Y] = ![flatVector ht p X,flatVector ht p Y] := by funext i; fin_cases i <;> rfl
  have hiFlat : LinearIndependent ℝ ![flatVector ht p X,flatVector ht p Y] :=
    he ▸ (hi' : LinearIndependent ℝ (F ∘ ![X,Y]))
  rw [(intrinsic_bracketEnergy ht p X Y).2,Background.bracketEnergy_zero_iff_angular _ _ _
    (Cheeger.point_unit p.1) (Cheeger.point_unit p.2) (flatVector_tangent ht p X) (flatVector_tangent ht p Y) hiFlat (by positivity)]
  apply exists_congr
  intro b
  apply and_congr_right
  intro hb
  rw [← (Submodule.map_injective_of_injective S.injective).eq_iff,
    Background.map_cometric_angularPlane hb,Submodule.map_span]
  simp [Set.image_pair,flatVector,S]

/-- A single quadratic bound for all positive times at least 1/2, in the
round-normalized coordinates for the lifted plane. It compares squared base
and orthogonal-projector displacements with the actual curvature numerator. -/
theorem intrinsic_controls_projection {t : ℝ} (ht : 0<t) (hhalf : 1/2≤t)
    (p : Petersen.Total) (X Y : E₄)
    (hx : round (flatVector ht p X) (flatVector ht p X)=1)
    (hy : round (flatVector ht p Y) (flatVector ht p Y)=1)
    (hxy : round (flatVector ht p X) (flatVector ht p Y)=0)
    (hsmall : curvatureNumerator (Cheeger.totalMetric ht) p X Y < 1/8) :
    ∃ q u w : Background.Vec, lengthSq q=1 ∧ lengthSq u=1 ∧ lengthSq w=1 ∧
      Cheeger.point p.1 ⬝ᵥ u=0 ∧ q ⬝ᵥ w=0 ∧ bracketEnergy (Cheeger.point p.1,q) (u,0) (0,w) (t^3/4)=0 ∧
      ∀ z, round z z=1 → lengthSq (Cheeger.point p.2-q) +
        (projectionForm (flatVector ht p X) (flatVector ht p Y) z-projectionForm (u,0) (0,w) z)^2 ≤
          65536 * curvatureNumerator (Cheeger.totalMetric ht) p X Y := by
  have hle := (intrinsic_bracketEnergy ht p X Y).1
  have hr : 0<t^3/4 := by positivity
  obtain ⟨q,u,w,hq,hu,hw,hpu,hqw,hz,hd⟩ := close_zero_projection
    (p:=Cheeger.ambientPoint p) (Cheeger.point_unit p.1) (Cheeger.point_unit p.2) hx hy hxy
    (flatVector_tangent ht p X) (flatVector_tangent ht p Y) hr (by linarith only [hle,hsmall])
  refine ⟨q,u,w,hq,hu,hw,hpu,hqw,hz,?_⟩
  intro z hprobe
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hhalf 3
  have hn : max 33 (16/(t^3/4)) ≤ 512 := max_le (by norm_num) ((div_le_iff₀ hr).mpr (by norm_num at hpow; linarith))
  have H := (hd z hprobe).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ)≤64)) (energy_nonneg _ _ _ hr.le))
  change lengthSq ((Cheeger.ambientPoint p).2-q) + _ ≤ _
  linarith only [H,hle]

end Petersen.BackgroundTime
