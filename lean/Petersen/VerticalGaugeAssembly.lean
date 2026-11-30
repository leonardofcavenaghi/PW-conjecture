import Petersen.VerticalGaugeChannel
import Petersen.SmoothFamily

/-! # The actual Schur metric in the pure d channel along the equator -/

noncomputable section
open Manifold Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background FlatCoordinates Perturbation MetricFamily
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

def pureD (d : ℝ) : Amplitudes := ⟨0,0,0,d⟩

def givenForm {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (s : ℝ) (p : Petersen.Total) : LinearMap.BilinForm ℝ E₄ :=
  (prescribedTensor ht a f s p).comp (Cheeger.ambientD p).toLinearMap (Cheeger.ambientD p).toLinearMap

theorem givenForm_spec {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (s : ℝ) (p : Petersen.Total) (x y : E₄) :
    givenForm ht a f s p x y = prescribed ht a f s p x y := prescribedTensor_apply ht a f s p _ _

private theorem givenForm_symm {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (s : ℝ) (p : Petersen.Total) (x y : E₄) :
    givenForm ht a f s p x y = givenForm ht a f s p y x := prescribedTensor_symmetric ht a f s p _ _

theorem vertical_agree {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (s : ℝ) (hf : SmoothCorrections f) (hpos : FamilyPositive ht a f s) (p : Petersen.Total) (X : E₄) (z : E₂) :
    (smoothTotal ht a f s hf hpos).inner p X (0,z) = givenForm ht a f s p X (0,z) := by
  obtain ⟨x,y⟩ := X
  let G : LinearMap.BilinForm ℝ E₄ := ((smoothTotal ht a f s hf hpos).inner p).toLinearMap₁₂
  let M := givenForm ht a f s p
  change G (x,y) (0,z) = M (x,y) (0,z)
  rw [show ((x,y):E₄) = (x,0)+(0,y) by simp]
  simp only [map_add,LinearMap.add_apply]
  exact congrArg₂ (·+·) ((smooth_mixed ht a f s hf hpos p x z).trans (givenForm_spec ht a f s p _ _).symm)
    ((smooth_vertical ht a f s hf hpos p y z).trans (givenForm_spec ht a f s p _ _).symm)

/-- Every perturbing tensor kills the horizontal angular lift in the pure d
family, including any third-order vertical correction. -/
private theorem fixed_horizontal {t : ℝ} (ht : 0<t) (d : ℝ) (f : Petersen.Total → CorrectionValues)
    (s : ℝ) (p : Petersen.Total) (hp : Equatorial (Cheeger.ambientPoint p) ez) (u : ℝ) (H Z : E₄)
    (hH : Cheeger.ambientD p H = angular (Cheeger.ambientPoint p) ez u (t/(1+t)*u)) :
    givenForm ht (pureD d) f s p H Z = (Cheeger.totalMetric ht).inner p H Z := by
  let P := Cheeger.ambientPoint p
  have hw : ex ⬝ᵥ ez = 0 := by norm_num [ex,ez,dotProduct,Fin.sum_univ_three]; exact Or.inl rfl
  have hz := vertical_channel_horizontal hp hw ht u (Cheeger.ambientD p Z)
  simp only at hz
  change prescribedTensor ht (pureD d) f s p (Cheeger.ambientD p H) (Cheeger.ambientD p Z) = _
  rw [prescribedTensor_apply,Cheeger.totalMetric_inner,Cheeger.totalPair,hH]
  simp [pureD,first,second,third,hz.1,hz.2]

private theorem angular_horizontal_intrinsic {t : ℝ} (ht : 0<t) (p : Petersen.Total)
    (hp : Equatorial (Cheeger.ambientPoint p) ez) (u : ℝ) (H : E₄)
    (hH : Cheeger.ambientD p H = angular (Cheeger.ambientPoint p) ez u (t/(1+t)*u)) :
    Horizontal (Cheeger.totalMetric ht) p H := by
  intro Z hZ
  have hz : Z.1 = 0 := (projDifferential_apply p Z).symm.trans hZ
  have hD : Cheeger.ambientD p Z = (0,Cheeger.sphereDifferential p.2 Z.2) := Prod.ext
    (by change Cheeger.sphereDifferential p.1 Z.1 = 0; rw [hz]; exact (Cheeger.sphereDifferential p.1).map_zero) rfl
  rw [Cheeger.totalMetric_inner,Cheeger.totalPair,hH,hD]
  exact (angular_horizontal hp ht _ _).2 rfl _ (Cheeger.ambientD_tangent p Z).2

private theorem angular_lift {t : ℝ} (ht : 0<t) (d : ℝ) (f : Petersen.Total → CorrectionValues) (s : ℝ)
    (hf : SmoothCorrections f) (hpos : FamilyPositive ht (pureD d) f s) (p : Petersen.Total)
    (hp : Equatorial (Cheeger.ambientPoint p) ez) (X : E₄) (hx : Cheeger.ambientD p X ∈ angularPlane (Cheeger.ambientPoint p) ez) :
    ∃ H : E₄, ∃ z : E₂, X = H+(0,z) ∧ Horizontal (Cheeger.totalMetric ht) p H ∧
      Horizontal (smoothTotal ht (pureD d) f s hf hpos) p H ∧
      ∀ Z, givenForm ht (pureD d) f s p H Z = (Cheeger.totalMetric ht).inner p H Z := by
  obtain ⟨u,v,hu⟩ := mem_angularPlane.mp hx
  let P := Cheeger.ambientPoint p
  obtain ⟨H,hH⟩ := (Cheeger.ambientD_range p _).2 (angular_tangent P ez u (t/(1+t)*u))
  have he : X.1 = H.1 := Cheeger.sphereDifferential_injective p.1 ((congrArg Prod.fst hu).symm.trans (congrArg Prod.fst hH).symm)
  have hh := angular_horizontal_intrinsic ht p hp u H hH
  have hpres := fixed_horizontal ht d f s p hp u H
  refine ⟨H,X.2-H.2,Prod.ext (by simp [he]) (by simp),hh,?_,fun Z => hpres Z hH⟩
  intro Z hz
  have hZ : Z = (0,Z.2) := Prod.ext ((projDifferential_apply p Z).symm.trans hz) rfl
  rw [hZ,vertical_agree,hpres _ hH]
  exact hh _ (projDifferential_apply p (0,Z.2))

/-- On the entire distinguished torus, the Schur-assembled metric in the pure
d family agrees exactly on all angular vectors with its prescribed polynomial.
In particular its d² coefficient is the explicit Gram correction there. -/
theorem pureD_assembled_angular {t : ℝ} (ht : 0<t) (d : ℝ) (f : Petersen.Total → CorrectionValues) (s : ℝ)
    (hf : SmoothCorrections f) (hpos : FamilyPositive ht (pureD d) f s) (p : Petersen.Total)
    (hp : Equatorial (Cheeger.ambientPoint p) ez) (X Y : E₄)
    (hx : Cheeger.ambientD p X ∈ angularPlane (Cheeger.ambientPoint p) ez)
    (hy : Cheeger.ambientD p Y ∈ angularPlane (Cheeger.ambientPoint p) ez) :
    assembled ht (pureD d) f s p X Y = prescribed ht (pureD d) f s p X Y := by
  obtain ⟨H,z,hX,hH,hH',hpres⟩ := angular_lift ht d f s hf hpos p hp X hx
  obtain ⟨K,v,hY,hK,hK',_⟩ := angular_lift ht d f s hf hpos p hp Y hy
  let g := smoothTotal ht (pureD d) f s hf hpos
  let G : LinearMap.BilinForm ℝ E₄ := (g.inner p).toLinearMap₁₂
  let M := givenForm ht (pureD d) f s p
  have he : G H K = M H K := by
    rw [show G H K = _ from (smooth_projection ht (pureD d) f s hf hpos p).2 H K hH' hK',hpres,
      (Cheeger.background_projection ht p).2 H K hH hK,smoothBase_inner,Cheeger.baseMetric_inner]
    simp [pureD,base,baseRound,Cheeger.basePair]
  rw [←smoothTotal_assembled ht (pureD d) f s hf hpos,←givenForm_spec]
  change G X Y = M X Y
  rw [hX,hY]
  simp only [map_add,LinearMap.add_apply]
  have hvl : G (0,z) K = M (0,z) K := (g.symm p (0,z) K).trans ((vertical_agree ht _ f s hf hpos p K z).trans
    (givenForm_symm ht _ f s p K (0,z)))
  rw [he,hvl,show G H (0,v) = M H (0,v) from vertical_agree ht _ f s hf hpos p H v,
    show G (0,z) (0,v) = M (0,z) (0,v) from vertical_agree ht _ f s hf hpos p (0,z) v]

end Petersen.GaugeComparison
