import Petersen.VerticalGaugeAssembly
import Petersen.SchurTaylor
import Petersen.SmoothDeformation

/-! # The first derivative of the full assembled metric -/

noncomputable section
open Manifold Filter Topology Matrix
open scoped ContDiff Matrix
namespace Petersen.MetricFamily
open Background Perturbation GaugeComparison
local notation "T" => Background.Total

theorem paired_frame_ext (K : Block) (J M : LinearMap.BilinForm ℝ E₄)
    (hV : ∀ X z, J X (0,z) = M X (0,z)) (hsJ : ∀ X Y, J X Y = J Y X)
    (hsM : ∀ X Y, M X Y = M Y X)
    (hH : ∀ i j, J (graphFrame K i) (graphFrame K j) = M (graphFrame K i) (graphFrame K j)) (X Y : E₄) :
    J X Y = M X Y := by
  let H := fun X : E₄ => ∑ i, (X.1 i) • graphFrame K i
  have h₁ (U : E₄) : (H U).1 = U.1 := by
    ext i
    simp [H,graphFrame,sphereFrame,EuclideanSpace.basisFun_apply,PiLp.single_apply,Fin.sum_univ_two]
    fin_cases i <;> simp
  have he (U : E₄) : U = H U + (0,U.2-(H U).2) := Prod.ext (by simp [h₁]) (by simp)
  have hh : J (H X) (H Y) = M (H X) (H Y) := by
    simp only [H,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hH]
  rw [he X,he Y]; simp only [map_add,LinearMap.add_apply,hh,hV]
  rw [hsJ (0,_) (H Y),hV,hsM (H Y) (0,_)]

private theorem deriv_poly (a b c d : ℝ) : deriv (fun s => a+s*b+s^2*c+s^3*d) 0 = b := by
  have h := polynomial_coeff a b c d (1:Fin 4)
  change iteratedDeriv 1 (fun s => a+s*b+s^2*c+s^3*d) 0 / ↑(1:ℕ).factorial = b at h
  simpa using h

/-- For all amplitudes and every pair of tangent vectors, the assembled
family has the prescribed linear coefficient. -/
theorem assembled_first {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues)
    (hf : SmoothCorrections f) (p : Petersen.Total) (X Y : E₄) :
    deriv (fun s => assembled ht a f s p X Y) 0 =
      first (Cheeger.ambientPoint p) ht a (Cheeger.ambientD p X) (Cheeger.ambientD p Y) := by
  let P := Cheeger.ambientPoint p
  let A : E₄ →L[ℝ] T := Cheeger.ambientD p
  let F := fun s => fullForm ht a f s p
  have hdet := (eventually_vert_positive ht a hf).self_of_nhds p
  have hsm : ContDiffAt ℝ ∞ F 0 := contMDiffAt_iff_contDiffAt.mp
    (fullForm_smoothAt ht a f hf (contDiff_id.contMDiff) contMDiff_const (0:ℝ) hdet.isUnit_det.ne_zero)
  have hF := hsm.differentiableAt (by simp)
  let J := ((deriv F 0).bilinearComp A A).toLinearMap₁₂
  let M := (first P ht a).comp A.toLinearMap A.toLinearMap
  have hJ (U V : E₄) : deriv (fun s => assembled ht a f s p U V) 0 = J U V := by
    have he : (fun s => assembled ht a f s p U V) =ᶠ[𝓝 0] fun s => F s (A U) (A V) := by
      filter_upwards [eventually_vert_positive ht a hf] with s hs
      exact (smoothTotal_assembled ht a f s hf hs p U V).symm
    rw [he.deriv_eq]
    simpa only [map_zero,add_zero,J] using ((hF.hasDerivAt.clm_apply (hasDerivAt_const 0 (A U))).clm_apply (hasDerivAt_const 0 (A V))).deriv
  have hsym (U V : E₄) : J U V = J V U := by
    rw [←hJ,←hJ]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [eventually_vert_positive ht a hf] with s hs
    rw [←smoothTotal_assembled ht a f s hf hs,←smoothTotal_assembled ht a f s hf hs]
    exact (smoothTotal ht a f s hf hs).symm p U V
  have hV (U : E₄) (z : E₂) : J U (0,z) = M U (0,z) := by
    rw [←hJ]
    have he : (fun s => assembled ht a f s p U (0,z)) =ᶠ[𝓝 0] (fun s => prescribed ht a f s p U (0,z)) := by
      filter_upwards [eventually_vert_positive ht a hf] with s hs
      rw [←smoothTotal_assembled ht a f s hf hs,vertical_agree,givenForm_spec]
    rw [he.deriv_eq]
    exact deriv_poly _ _ _ _
  let K := backgroundShift ht a f p
  have hH (i j : Fin 2) : J (graphFrame K i) (graphFrame K j) = M (graphFrame K i) (graphFrame K j) := by
    let e := graphFrame K
    let v := fun i => Cheeger.sphereDifferential p.1 (sphereFrame i)
    have heq (i : Fin 2) : A (e i) = lift P t (v i) := (Cheeger.horizontal_graph ht p (e i)).1 (graphFrame_horizontal ht a f p i)
    have hv (i : Fin 2) : P.1 ⬝ᵥ v i = 0 := (Cheeger.ambientD_tangent p (e i)).1
    change J (e i) (e j) = first P ht a (A (e i)) (A (e j))
    rw [←hJ,heq,heq,first_horizontal ht (Cheeger.point_unit p.1) a _ _ (hv i) (hv j)]
    have h := congrArg (fun m : Block => m i j) (assembled_horizontal_coefficients ht a f p).1
    change (coeff (horizontalBlock ht a f p) 1) i j = _ at h
    simp only [coeff,Matrix.of_apply,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,horizontalBlock] at h
    apply h.trans
    simp only [baseBlock,Matrix.of_apply,base]
    let β := baseRound t (ez ⨯₃ P.1)
    have hpoly : (fun s => baseRound t (v i) (v j) +
        (s*a.c+s^2*a.c^2*β (ez ⨯₃ P.1))*β (v i)*β (v j)) =
      (fun s => baseRound t (v i) (v j) + s*(a.c*β (v i)*β (v j)) +
        s^2*(a.c^2*β (ez ⨯₃ P.1)*β (v i)*β (v j)) + s^3*0) := by funext s; ring
    change deriv (fun s => baseRound t (v i) (v j) + (s*a.c+s^2*a.c^2*β (ez ⨯₃ P.1))*β (v i)*β (v j)) 0 = _
    rw [hpoly,deriv_poly]
  exact (hJ X Y).trans (paired_frame_ext K J M hV hsym (fun U V => first_swap P ht a (A U) (A V)) hH X Y)

end Petersen.MetricFamily
