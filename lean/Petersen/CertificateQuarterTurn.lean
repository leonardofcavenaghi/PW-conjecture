import Petersen.CertificateGlobalRay
import Petersen.DiagonalRotation

/-! # Covariance of the normalized axis tests under a quarter turn -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Matrix Perturbation MetricFamily Manifold
open scoped Matrix Manifold ContDiff

/-- The orientation-preserving quarter turn taking the certificate's y axis to the global x axis. -/
def quarterTurn : Background.Vec →L[ℝ] Background.Vec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ![v 1,-v 0,v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r v => by ext i; fin_cases i <;> simp }

theorem quarterTurn_apply (v : Background.Vec) : quarterTurn v = ![v 1,-v 0,v 2] := rfl
theorem quarterTurn_dot (v w : Background.Vec) : quarterTurn v ⬝ᵥ quarterTurn w = v ⬝ᵥ w := by
  simp [quarterTurn_apply,Matrix.vec3_dotProduct]; ring
theorem quarterTurn_cross (v w : Background.Vec) : quarterTurn (v ⨯₃ w) = quarterTurn v ⨯₃ quarterTurn w := by
  ext i; fin_cases i <;> simp [quarterTurn_apply,crossProduct] <;> ring
@[simp] theorem quarterTurn_y : quarterTurn ey = ex := by ext i; fin_cases i <;> norm_num [quarterTurn_apply,ex,ey]; rfl
@[simp] theorem quarterTurn_z : quarterTurn ez = ez := by ext i; fin_cases i <;> norm_num [quarterTurn_apply,ez]; rfl

abbrev quarterPair := RotationExpansion.diagonal quarterTurn

theorem quarterPair_metric (P X Y : Background.Total) {t : ℝ} (ht : 0<t) :
    Background.metric (quarterPair P) ht (quarterPair X) (quarterPair Y) = Background.metric P ht X Y :=
  RotationExpansion.metric_diagonal quarterTurn quarterTurn_dot P X Y ht

theorem quarterPair_killing (P : Background.Total) (w : Background.Vec) :
    Background.rotation (quarterPair P) (quarterTurn w) = quarterPair (Background.rotation P w) :=
  Prod.ext (quarterTurn_cross w P.1).symm (quarterTurn_cross w P.2).symm

theorem quarterPair_vertical (P : Background.Total) (w : Background.Vec) :
    Perturbation.V (quarterPair P) (quarterTurn w) = quarterPair (Perturbation.V P w) :=
  Prod.ext quarterTurn.map_zero.symm (quarterTurn_cross _ _).symm

theorem quarterPair_base (p X Y : Background.Vec) (t c q : ℝ) :
    base (quarterTurn p) t c q (quarterTurn X) (quarterTurn Y) = base p t c q X Y := by
  have h := quarterTurn_cross ez p
  rw [quarterTurn_z] at h
  simp only [base,baseRound,←h,quarterTurn_dot]

theorem quarterPair_second (P X Y : Background.Total) (f : CorrectionValues) :
    pureSecond P X Y ey = Perturbation.second (quarterPair P) (t:=1) (by norm_num) pureAmplitudes f
      (quarterPair X) (quarterPair Y) := by
  rw [← pureSecond_global]
  have hy := quarterPair_killing P ey
  have hz := quarterPair_killing P ez
  have hv := quarterPair_vertical P ez
  simp only [quarterTurn_y,quarterTurn_z] at hy hz hv
  simp only [pureSecond,hy,hz,hv,quarterPair_metric]

theorem rayLinear_y_rotated (c s : ℝ) (d : Certificate.Vec) (t : ℝ) (i j : Fin 4) :
    rayLinear .y c s d t i j =
      Perturbation.first (quarterPair (rayPoint c s d t)) (t:=1) (by norm_num) pureAmplitudes
        (quarterPair (rayColumn c s d t i)) (quarterPair (rayColumn c s d t j)) := by
  let P := rayPoint c s d t
  let X := rayColumn c s d t
  let g := Background.metric P (t:=1) (by norm_num)
  let K := Background.rotation P
  let v := Perturbation.V P ez
  change g (X i) (K ez)*g (X j) (K ez) +
    (g (X i) (K ey)*g (X j) v + g (X j) (K ey)*g (X i) v)*(1/2) = _
  change _ = Perturbation.first (quarterPair P) (t:=1) (by norm_num) pureAmplitudes (quarterPair (X i)) (quarterPair (X j))
  have hy := quarterPair_killing P ey
  have hz := quarterPair_killing P ez
  have hv := quarterPair_vertical P ez
  simp only [quarterTurn_y,quarterTurn_z] at hy hz hv
  simp [Perturbation.first,pureAmplitudes,sym_apply,flat,hy,hz,hv,quarterPair_metric,g,K,v,
    Background.metric_symmetric P (t:=1) (by norm_num) (X i),
    Background.metric_symmetric P (t:=1) (by norm_num) (X j)]
  ring

def quarterSphere (p : Sphere₂) : Sphere₂ :=
  sphereOfCoords (quarterTurn (Cheeger.point p)) ((quarterTurn_dot _ _).trans (Cheeger.point_unit p))
@[simp] theorem quarterSphere_point (p : Sphere₂) :
    Cheeger.point (quarterSphere p) = quarterTurn (Cheeger.point p) := sphereOfCoords_point _ _

theorem quarterSphere_smooth : ContMDiff (𝓡 2) (𝓡 2) ∞ quarterSphere := by
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  exact (Cheeger.coords.symm.toContinuousLinearMap.contMDiff.comp
    (quarterTurn.contMDiff.comp Cheeger.point_smooth)).codRestrict_sphere (n := 2) fun p => (quarterSphere p).property

def quarterSphereD (p : Sphere₂) := mfderiv (𝓡 2) (𝓡 2) quarterSphere p

theorem quarterSphereD_spec (p : Sphere₂) (v : E₂) :
    Cheeger.sphereDifferential (quarterSphere p) (quarterSphereD p v) =
      quarterTurn (Cheeger.sphereDifferential p v) := by
  have he : Cheeger.point ∘ quarterSphere = quarterTurn ∘ Cheeger.point := funext quarterSphere_point
  have h : mfderiv (𝓡 2) 𝓘(ℝ,Background.Vec) (Cheeger.point ∘ quarterSphere) p =
      mfderiv (𝓡 2) 𝓘(ℝ,Background.Vec) (quarterTurn ∘ Cheeger.point) p := by rw [he]
  simp only [mfderiv_comp p (Cheeger.point_smooth.mdifferentiable (by simp) _)
    (quarterSphere_smooth.mdifferentiable (by simp) _),mfderiv_comp p (quarterTurn.hasMFDerivAt.mdifferentiableAt)
    (Cheeger.point_smooth.mdifferentiable (by simp) _),mfderiv_eq_fderiv,quarterTurn.fderiv,Cheeger.sphereDifferential_eq] at h
  exact congrArg (fun l : E₂ →L[ℝ] Background.Vec => l v) h

end Petersen.Certificate.BackgroundJets
