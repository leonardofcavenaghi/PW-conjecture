import Petersen.MetricTaylorCoefficient
import Petersen.MixedSchurRows

/-! # The second coefficient of the geometric Schur metric on arbitrary tangent vectors -/

noncomputable section
namespace Petersen.GaugeComparison
open Background Perturbation MetricFamily Matrix
open scoped Matrix Manifold
local notation "T" => Background.Total

def projectedLift (p : Petersen.Total) (t : ℝ) : E₄ →ₗ[ℝ] T :=
  let B := (Cheeger.sphereDifferential p.1).toLinearMap.comp (LinearMap.fst ℝ E₂ E₂)
  B.prod ((t/(1+t)) • ((crossProduct.flip (Cheeger.point p.2)).comp ((crossProduct (Cheeger.point p.1)).comp B)))

theorem projectedLift_apply (p : Petersen.Total) (t : ℝ) (X : E₄) :
    projectedLift p t X = lift (Cheeger.ambientPoint p) t (Cheeger.ambientD p X).1 := rfl

private def baseCoords : E₄ →ₗ[ℝ] Components where
  toFun X := components X.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rowMap (p : Petersen.Total) (F : Tensor) : T →ₗ[ℝ] Components where
  toFun U := verticalRow p U F
  map_add' U W := by funext i; simp [verticalRow]
  map_smul' s U := by funext i; simp [verticalRow]

private theorem pairsymm {C : Block} (hC : C.IsSymm) (x y : Components) :
    Schur.pair C x y=Schur.pair C y x := by
  simpa only [Schur.pair,hC.eq] using dotProduct_transpose_mulVec C x y

private theorem basecoeff_symm (p : Sphere₂) (t : ℝ) (a : Amplitudes) :
    (coeff (fun s => baseBlock t a s p) 2).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  change iteratedDeriv 2 (fun s=>base _ t a.c s _ _) 0/_=iteratedDeriv 2 (fun s=>base _ t a.c s _ _) 0/_
  congr 2
  funext s
  dsimp [base,baseRound]
  rw [dotProduct_comm (Cheeger.sphereDifferential p (frame j)) (Cheeger.sphereDifferential p (frame i))]
  ring

private theorem pair_gram (A C : Block) (i j : Fin 2) :
    (A*C*Aᵀ) i j=Schur.pair C (A i) (A j) := by
  simp only [Schur.pair,Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

/-- On the full tangent bundle, the difference between the actual second tensor and
its prescribed value is horizontal in both arguments. Its horizontal block is
the second base coefficient plus the vertical inverse Gram of the first mixed rows. -/
theorem full_schur_second {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (hf : SmoothCorrections f) (p : Petersen.Total) (X Y : E₄) :
    let P := Cheeger.ambientPoint p
    let D := Cheeger.ambientD p
    let H := projectedLift p t
    let F := first P ht a
    let S := second P ht a (f p)
    metricCoefficient 2 ht a f p X Y = S (D X) (D Y)-S (H X) (H Y) +
      Schur.pair (coeff (fun s=>baseBlock t a s p.1) 2) (components X.1) (components Y.1) +
      Schur.pair (verticalBlock ht a f 0 p)⁻¹ (verticalRow p (H X) F) (verticalRow p (H Y) F) := by
  intro P D H F S
  let K := backgroundShift ht a f p
  let e := graphFrame K
  let A := coeff (fun s=>baseBlock t a s p.1) 2
  let C := (verticalBlock ht a f 0 p)⁻¹
  let N := coeff (adaptedMixedBlock ht a f p) 1
  let B := baseCoords
  let R := (rowMap p F).comp H
  let D₀ : E₄ →ₗ[ℝ] T := D.toLinearMap
  let M := S.comp D₀ D₀-S.comp H H + A.toBilin'.comp B B + C.toBilin'.comp R R
  have m (U W : E₄) : M U W=S (D U) (D W)-S (H U) (H W)+
      Schur.pair A (B U) (B W)+Schur.pair C (R U) (R W) := by
    simp [M,D₀,LinearMap.BilinForm.comp_apply,Matrix.toBilin'_apply',Schur.pair]
    rfl
  refine Eq.trans ?_ (m X Y)
  apply paired_frame_ext K _ M _ (metricCoefficient_symm 2 ht a f hf p) _ _ X Y
  · intro U z
    have hz : H (0,z)=0 := by
      change lift P t (Cheeger.sphereDifferential p.1 0)=0
      simp [lift]
    rw [m]
    have hb : B (0,z)=0 := rfl
    have hR : R (0,z)=0 := by change rowMap p F (H (0,z))=0; rw [hz,map_zero]
    simp only [hz,hb,hR,Schur.pair,map_zero,mulVec_zero,dotProduct_zero,add_zero,sub_zero]
    exact metricCoefficient_vertical 2 ht a f hf p U z
  · intro U W
    have hC : C.IsSymm := by change (verticalBlock ht a f 0 p)⁻¹ᵀ=_; rw [Matrix.transpose_nonsing_inv,(vertical_symmetric ht a f 0 p).eq]
    rw [m,m,second_swap P ht a (f p) (D U) (D W),second_swap P ht a (f p) (H U) (H W),
      pairsymm (basecoeff_symm p.1 t a) (B U) (B W),pairsymm hC (R U) (R W)]
  · intro i j
    change metricCoefficient 2 ht a f p (e i) (e j)=M (e i) (e j)
    have he (k : Fin 2) : D (e k)=H (e k) := (Cheeger.horizontal_graph ht p (e k)).1 (graphFrame_horizontal ht a f p k)
    have hR (k : Fin 2) : R (e k)=N k := by
      funext l
      have hh := adaptedMixed_coeff ht a f p k l (1:Fin 4)
      change N k l=F (D (e k)) (Cheeger.ambientD p (0,sphereFrame l)) at hh
      rw [he] at hh
      change N k l=F (H (e k)) (Cheeger.sphereDifferential p.1 0, Cheeger.sphereDifferential p.2 (sphereFrame l)) at hh
      rw [map_zero] at hh
      exact hh.symm
    have hb (k : Fin 2) : B (e k)=Pi.single k 1 := by
      funext l
      simp [B,baseCoords,components,e,graphFrame,sphereFrame,EuclideanSpace.basisFun_apply,PiLp.single_apply,Pi.single_apply]
    rw [m,he,he,sub_self,zero_add,hR,hR,hb,hb,←pair_gram]
    have hA : Schur.pair A (Pi.single i 1) (Pi.single j 1)=A i j := by
      rw [Schur.pair,←Matrix.toBilin'_apply',Matrix.toBilin'_single]
    rw [hA,←assembled_coefficient_form 2 ht a f hf]
    exact congrArg (fun M : Block=>M i j) (assembled_horizontal_coefficients ht a f p).2.1

end Petersen.GaugeComparison
