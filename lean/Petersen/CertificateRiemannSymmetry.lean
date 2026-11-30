import Petersen.CertificateRiemannRay

/-! # Curvature symmetries of the normalized-coordinate Schur metric -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix MetricFamily
open scoped Matrix

private theorem symmetric_poly {A B C : Block} (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm) (q : ℝ) :
    (blockPolynomial A B C q).IsSymm := (hA.add (hB.smul q)).add (hC.smul (q^2))

theorem chartSchurMetric_symmetric {c s : ℝ} (hc : c^2+s^2=1) (ax : Axis) (d : Vec) (t q : ℝ) (i j : Fin 4) :
    chartSchurMetric ax c s d t q i j=chartSchurMetric ax c s d t q j i := by
  have hG := rayInitial_symmetric hc d t
  have hH := rayLinear_symmetric ax c s d t
  have hK := rayQuadratic_symmetric ax c s d t
  by_cases hi : i.val<2 <;> by_cases hj : j.val<2
  · let A := blockPolynomial (baseConstant c s d t) (baseLinear c s d t) (baseQuadratic c s d t) q
    let B := blockPolynomial (mixedEntries (rayInitial c s d t)) (mixedEntries (rayLinear ax c s d t))
      (mixedEntries (rayQuadratic ax c s d t)) q
    let C := blockPolynomial (verticalEntries (rayInitial c s d t)) (verticalEntries (rayLinear ax c s d t))
      (verticalEntries (rayQuadratic ax c s d t)) q
    have hA : A.IsSymm := by
      apply symmetric_poly <;> apply Matrix.IsSymm.ext <;> intro a b
      · simp only [baseConstant,Matrix.of_apply,dotProduct_comm]
      · simp only [baseLinear,Matrix.of_apply,mul_comm]
      · simp only [baseQuadratic,Matrix.of_apply,rayBaseTwo]
        ring
    have hC : C.IsSymm := symmetric_poly (Matrix.IsSymm.ext fun _ _=>hG _ _)
      (Matrix.IsSymm.ext fun _ _=>hH _ _) (Matrix.IsSymm.ext fun _ _=>hK _ _) q
    have hs : (Schur.upperBlock A B C).IsSymm := by
      change (A+B*C⁻¹*Bᵀ)ᵀ = _
      simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,hA.eq,
        Matrix.transpose_nonsing_inv,hC.eq,Schur.upperBlock,Matrix.mul_assoc]
    simp only [chartSchurMetric,hi,hj,↓reduceDIte]
    exact hs.apply ⟨j.val,hj⟩ ⟨i.val,hi⟩
  all_goals simp only [chartSchurMetric,hi,hj,↓reduceDIte,hG,hH,hK]

private theorem spatial_swap {c s : ℝ} (hc : c^2+s^2=1) (ax : Axis) (d : Vec) (q : ℝ) (n : ℕ) (i j : Fin 4) :
    spatialCoeff ax c s d i j n q=spatialCoeff ax c s d j i n q :=
  congrArg (coeffAt n) (funext fun t=>chartSchurMetric_symmetric hc ax d t q i j)

private theorem gamma_swap {c s : ℝ} (hc : c^2+s^2=1) (ax : Axis) (q : ℝ) (i j k : Fin 4) :
    rayGamma ax c s q i j k=rayGamma ax c s q j i k := by
  simp only [rayGamma,spatial_swap hc ax _ q 1 i j,add_comm]

private theorem dd_swap_tensor {c s : ℝ} (hc : c^2+s^2=1) (ax : Axis) (q : ℝ) (i j k l : Fin 4) :
    rayDD ax c s q i j k l = rayDD ax c s q j i k l := by
  simp only [rayDD,spatial_swap hc ax _ q 2 i j]

private theorem dd_swap_spatial (ax : Axis) (c s q : ℝ) (i j k l : Fin 4) :
    rayDD ax c s q i j k l = rayDD ax c s q i j l k := by
  simp only [rayDD,add_comm (basisDir k) (basisDir l)]
  ring

private def qpair (M : Mat₄) (u v : Vec) := ∑ a, ∑ b, M a b*(u a*v b)

private theorem qpair_swap {M : Mat₄} (hs : M.IsSymm) (u v : Vec) : qpair M u v=qpair M v u := by
  unfold qpair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [hs.apply a b,mul_comm (u b) (v a)]

private theorem rim_pairing (ax : Axis) (c s q : ℝ) (i j k l : Fin 4) :
    let G := rayGamma ax c s q
    let M := (rayMatrix ax c s q)⁻¹
    rayRiemann ax c s q i j k l = rayPrincipal ax c s q i j k l +
      (qpair M (G i l) (G j k)-qpair M (G i k) (G j l)) := by
  simp only [rayRiemann,qpair,mul_sub,Finset.sum_sub_distrib]

private theorem inv_symm {c s : ℝ} (hc : c^2+s^2=1) (ax : Axis) (q : ℝ) :
    (rayMatrix ax c s q)⁻¹.IsSymm := by
  have hs : (rayMatrix ax c s q).IsSymm := Matrix.IsSymm.ext fun i j=>chartSchurMetric_symmetric hc ax 0 0 q j i
  change (rayMatrix ax c s q)⁻¹ᵀ = _
  rw [Matrix.transpose_nonsing_inv,hs.eq]

theorem rayRiemann_swap_right {c s z : ℝ} (_h : GenericAngle c s z) (ax : Axis) (q : ℝ) (i j k l : Fin 4) :
    rayRiemann ax c s q i j k l = -rayRiemann ax c s q i j l k := by
  simp only [rim_pairing,rayPrincipal]
  ring

theorem rayRiemann_pair {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (q : ℝ) (i j k l : Fin 4) :
    rayRiemann ax c s q i j k l = rayRiemann ax c s q k l i j := by
  have hc : c^2+s^2=1 := by linarith [h.cos_sq,h.sin_sq]
  have hg (u v) : rayGamma ax c s q u v = rayGamma ax c s q v u := funext (gamma_swap hc ax q u v)
  simp only [rim_pairing,rayPrincipal,dd_swap_tensor hc ax q,dd_swap_spatial ax c s q,
    hg,qpair_swap (inv_symm hc ax q)]
  ring

theorem rayRiemann_swap_left {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (q : ℝ) (i j k l : Fin 4) :
    rayRiemann ax c s q i j k l = -rayRiemann ax c s q j i k l := by
  rw [rayRiemann_pair h ax q i j k l,rayRiemann_swap_right h ax q k l i j,rayRiemann_pair h ax q k l j i]

end Petersen.Certificate.BackgroundJets
