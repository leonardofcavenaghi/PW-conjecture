import Petersen.SphereRotation
import Petersen.AngularVariation

/-! # The two terms in the pullback's quadratic coefficient

On an angular chart, the rotation brackets have affine metric entries. The
quadratic product is precisely the Gram tensor in Lemma 6.1.
-/

noncomputable section
open Matrix Petersen.Background Petersen.Perturbation
open scoped Matrix
namespace Petersen.RotationExpansion
local notation "V" => Background.Vec
local notation "T" => Background.Total

/-- The first part of the second coefficient is the quadratic tensor Q_h,
written as the double sum over the constant axes. -/
theorem quadratic_gram {ι : Type*} [Fintype ι] (w : ι → V) (dx dy : ι → ℝ)
    (p : T) {t : ℝ} (ht : 0<t) :
    metric p ht (rotation p (∑ i, dx i • w i)) (rotation p (∑ j, dy j • w j)) / 4 =
      (∑ i, ∑ j, metric p ht (rotation p (w i)) (rotation p (w j)) *
        ((dx i*dy j + dy i*dx j)/2)) / 4 := by
  let G := fun i j => metric p ht (rotation p (w i)) (rotation p (w j))
  have sym (i j) : G j i = G i j := metric_symmetric _ _ _ _
  have swap : (∑ i, ∑ j, G i j * (dy i * dx j)) = ∑ i, ∑ j, G i j * (dx i * dy j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym]; ring
  have term (i j) : G i j * ((dx i*dy j + dy i*dx j)/2) =
      G i j * (dx i*dy j)/2 + G i j * (dy i*dx j)/2 := by ring
  change _ = (∑ i, ∑ j, G i j * _)/4
  simp only [term,Finset.sum_add_distrib,← Finset.sum_div,swap]
  simp only [← Cheeger.ambientForm_apply ht,map_sum,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  simp only [G,← Cheeger.ambientForm_apply ht]
  congr 1
  rw [← add_div]
  conv_lhs => rw [Finset.sum_comm]
  have h (i j) : dy j * (dx i * Cheeger.ambientForm t p (rotation p (w i)) (rotation p (w j))) =
      Cheeger.ambientForm t p (rotation p (w i)) (rotation p (w j)) * (dx i*dy j) := by ring
  simp only [h]
  ring

local notation "Angle" => AngularVariation.Angle

/-- Bracket contribution evaluated on two angular vectors for an affine axis field. -/
def bracketEntry (P : Angle → T) (b u : V) (D : Angle →L[ℝ] V)
    {t : ℝ} (ht : 0<t) (X Y q : Angle) : ℝ :=
  let L := u + D q
  let p := P q
  (metric p ht (rotation p (D X ⨯₃ L)) (angular p b Y.1 Y.2) +
    metric p ht (angular p b X.1 X.2) (rotation p (D Y ⨯₃ L)))/8

/-- The bracket entries have vanishing second derivatives in the flat coordinates. -/
theorem bracket_hessian_zero (P : Angle → T) (b u : V) (D : Angle →L[ℝ] V)
    (hP : ∀ q, Equatorial (P q) b) {t : ℝ} (ht : 0<t) (X Y q : Angle) (v : Fin 2 → Angle) :
    iteratedFDeriv ℝ 2 (bracketEntry P b u D ht X Y) q v = 0 := by
  let F (Z : Angle) := (Cheeger.dotB b).comp (hat (D Z))
  let G : V →L[ℝ] ℝ := (1/8:ℝ) • (((Y.1+Y.2)/(2*(1+2*t))) • F X +
    ((X.1+X.2)/(2*(1+2*t))) • F Y)
  have he : bracketEntry P b u D ht X Y = fun r => G u + (G.comp D) r := by
    funext r
    let p := P r
    let L := u+D r
    have hc (Z W : Angle) : metric p ht (rotation p (D Z ⨯₃ L)) (angular p b W.1 W.2) =
        (W.1+W.2)/(2*(1+2*t)) * (F Z L) := by
      change Perturbation.flat p ht (rotation p (D Z ⨯₃ L)) (angular p b W.1 W.2) = _ * (b ⬝ᵥ (D Z ⨯₃ L))
      rw [rotation_flat_angular (hP r) ht, dotProduct_comm]
    change (_ + metric p ht (angular p b X.1 X.2) (rotation p (D Y ⨯₃ L)))/8 = _
    rw [metric_symmetric p ht (angular p b X.1 X.2), hc X Y, hc Y X]
    change _ = G u + G (D r)
    rw [← map_add]
    change _ = (1/8:ℝ) * (_ * F X L + _ * F Y L)
    ring
  rw [he,iteratedFDeriv_two_apply]
  have hd : fderiv ℝ (fun r => G u + (G.comp D) r) = fun _ => G.comp D :=
    funext fun r => ((G.comp D).hasFDerivAt.const_add (G u) (x := r)).fderiv
  rw [hd,fderiv_fun_const]
  rfl

/-- The linearized torus curvature annihilates the remaining bracket terms. -/
theorem bracket_operator_zero (P : Angle → T) (b u : V) (D : Angle →L[ℝ] V)
    (hP : ∀ q, Equatorial (P q) b) {t : ℝ} (ht : 0<t) (q : Angle) :
    let B := bracketEntry P b u D ht
    AngularVariation.operator (B AngularVariation.X AngularVariation.X)
      (B AngularVariation.Y AngularVariation.Y) (B AngularVariation.X AngularVariation.Y) q = 0 := by
  simp [AngularVariation.operator,bracket_hessian_zero P b u D hP ht]

end Petersen.RotationExpansion
