import Petersen.CertificateDiagonalRegularity

/-! # Exact curvature symmetries for normalized diagonal tests -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Filter Topology MetricFamily Matrix BackgroundCurvature
open scoped Matrix

theorem normalizedDiagMetric_symmetric {c s : ℝ} (hc : c^2+s^2=1) (a : DiagonalAxis) (d : Vec) (t q : ℝ) (i j : Fin 4) :
    normalizedDiagMetric a c s d t q i j=normalizedDiagMetric a c s d t q j i := by
  have hG := rayInitial_symmetric hc d t
  have hH := diagonalLinear_symmetric a c s d t
  by_cases hi : i.val<2 <;> by_cases hj : j.val<2
  · let A := baseConstant c s d t
    let B := mixedEntries (rayInitial c s d t)+q • mixedEntries (diagonalLinear a c s d t)
    let C := verticalEntries (rayInitial c s d t)+q • verticalEntries (diagonalLinear a c s d t)
    have hA : A.IsSymm := by apply Matrix.IsSymm.ext; intro u v; simp only [A,baseConstant,Matrix.of_apply,dotProduct_comm]
    have hC : C.IsSymm := (Matrix.IsSymm.ext (A:=verticalEntries (rayInitial c s d t)) fun _ _=>hG _ _).add
      ((Matrix.IsSymm.ext (A:=verticalEntries (diagonalLinear a c s d t)) fun _ _=>hH _ _).smul q)
    have hu : (Schur.upperBlock A B C).IsSymm := by
      change (A+B*C⁻¹*Bᵀ)ᵀ = _
      simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,hA.eq,Matrix.transpose_nonsing_inv,
        hC.eq,Schur.upperBlock,Matrix.mul_assoc]
    simp only [normalizedDiagMetric,hi,hj,↓reduceDIte]
    exact hu.apply ⟨j.val,hj⟩ ⟨i.val,hi⟩
  all_goals simp only [normalizedDiagMetric,hi,hj,↓reduceDIte,hG,hH]

section

variable {F : RayMetric} (h : ∀ d t q i j,F d t q i j=F d t q j i)

include h in
private theorem spatialJet_symm (q : ℝ) (d : Vec) (i j : Fin 4) :
    spatialJet F q d i j=spatialJet F q d j i := by
  have he : (fun t=>F d t q i j)=(fun t=>F d t q j i) := funext fun t=>h d t q i j
  simp only [spatialJet,he,h d 0 q i j]

private theorem dualPair_symm (M : Mat₄) (hM : M.IsSymm) (u v : Vec) :
    (∑ a, ∑ b,M a b*(u a*v b))=∑ a,∑ b,M a b*(v a*u b) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [hM.apply a b,mul_comm (u b) (v a)]

include h in
theorem metricCurvature_pair (q : ℝ) (i j k l : Fin 4) : metricCurvature F q i j k l=metricCurvature F q k l i j := by
  let J := spatialJet F q
  let M := (centerGram F q)⁻¹
  let P (u v : Vec) := ∑ a, ∑ b,M a b*(u a*v b)
  have hM : (centerGram F q).IsSymm := Matrix.IsSymm.ext fun a b=>h 0 0 q b a
  have hV : M.IsSymm := by change (centerGram F q)⁻¹ᵀ = _; rw [Matrix.transpose_nonsing_inv,hM.eq]
  have hP (u v : Vec) : P u v=P v u := dualPair_symm M hV u v
  have hJ (d a b) : J d a b=J d b a := spatialJet_symm h q d a b
  have hG (a b : Fin 4) : jetGamma J a b=jetGamma J b a := by
    funext k
    simp only [jetGamma,jetD,hJ (basisDir k) a b,add_comm]
  have hT (a b m n : Fin 4) : jetH J a b m n=jetH J b a m n := by simp only [jetH,hJ _ a b]
  have hS (a b m n : Fin 4) : jetH J a b m n=jetH J a b n m := by
    simp only [jetH,add_comm (basisDir m) (basisDir n)]; ring
  have R (a b m n : Fin 4) : metricCurvature F q a b m n =
      principalJet J a b m n + (P (jetGamma J a n) (jetGamma J b m)-P (jetGamma J a m) (jetGamma J b n)) := by
    simp only [metricCurvature,jetRiemann,P,mul_sub,Finset.sum_sub_distrib]; rfl
  simp only [R,principalJet,show ∀ a b m n,ddJet J a b m n=jetH J a b m n from fun _ _ _ _=>rfl,hT,hS,hG,hP]
  ring

theorem metricCurvature_swap_right (q : ℝ) (i j k l : Fin 4) :
    metricCurvature F q i j k l = -metricCurvature F q i j l k := by
  simp only [metricCurvature,jetRiemann,mul_sub,Finset.sum_sub_distrib]
  ring

include h in
theorem metricCurvature_swap_left (q : ℝ) (i j k l : Fin 4) :
    metricCurvature F q i j k l= -metricCurvature F q j i k l := by
  rw [metricCurvature_pair h q i j k l,metricCurvature_swap_right (F:=F) q k l i j,metricCurvature_pair h q k l j i]

end

end Petersen.Certificate.BackgroundJets
