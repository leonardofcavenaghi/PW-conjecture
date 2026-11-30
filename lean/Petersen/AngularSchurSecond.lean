import Petersen.FullSchurSecond
import Petersen.ActualAngularQuadratic

/-! # The Schur-completed second tensor on the flat tori -/

noncomputable section
open Matrix Manifold
open scoped Matrix Manifold
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background Perturbation MetricFamily
local notation "T" => Background.Total

theorem lift_angular {P : T} {b : Vec} (hq : Equatorial P b) (t u v : ℝ) :
    lift P t (angular P b u v).1=horizontalAngular P b t u := by
  apply Prod.ext
  · rfl
  simp [lift,horizontalAngular,angular,cross_cross_eq_smul_sub_smul',hq.first_unit,
    dotProduct_comm b P.1,hq.first_perp,smul_smul]

def angularBaseCoords {P : T} {b : Vec} (hp : Equatorial P b) (q U : Angle) :=
  components ((mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) (angleInclude q)) (angleInclude U)).1

/-- This formula uses the original first tensor and the actual inverse vertical block,
at the sphere point parametrized by the two longitudes. -/
theorem secondAngular_schur {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t) (a : Amplitudes)
    (f : Petersen.Total → CorrectionValues) (hf : SmoothCorrections f) (U W q : Angle) :
    let p := sphereParam hp (angleInclude q)
    let Q := torusPoint P b q
    let S := second Q ht a (f p)
    let H := horizontalAngular Q b t
    let row := fun u=>verticalRow p (H u) (first Q ht a)
    secondAngular hp ht a f U W q =
      S (angular Q b U.1 U.2) (angular Q b W.1 W.2)-S (H U.1) (H W.1)+
      Schur.pair (coeff (fun s=>baseBlock t a s p.1) 2) (angularBaseCoords hp q U) (angularBaseCoords hp q W)+
      Schur.pair (verticalBlock ht a f 0 p)⁻¹ (row U.1) (row W.1) := by
  intro p Q S H row
  let x:=angleInclude q
  let D := mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) x
  have hD (v : Angle) : Cheeger.ambientD p (D (angleInclude v))=angular Q b v.1 v.2 :=
    (sphereParam_differential hp x (angleInclude v)).trans (angular_differential hp (angleVector q) (angleVector v))
  have hP : Cheeger.ambientPoint p=Q := sphereParam_ambient hp x
  have hq : Equatorial Q b := equatorial_param hp (angleVector q)
  have hH (v : Angle) : projectedLift p t (D (angleInclude v)) = H v.1 := by
    rw [projectedLift_apply,hD,hP]; exact lift_angular hq _ _ _
  have h := full_schur_second ht a f hf p (D (angleInclude U)) (D (angleInclude W))
  dsimp only at h
  rw [hD,hD,hH,hH,hP] at h
  unfold secondAngular
  have he := assembled_coefficient_form 2 ht a f hf p (D (angleInclude U)) (D (angleInclude W))
  simpa only [Nat.factorial_two,Nat.cast_ofNat] using he.trans h

end Petersen.GaugeComparison
