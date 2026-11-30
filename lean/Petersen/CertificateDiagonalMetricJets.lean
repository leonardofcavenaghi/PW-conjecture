import Petersen.CertificateDiagonalHorizontal
import Petersen.CertificateRiemannCoefficients

/-! # The first variation and the quadratic horizontal Schur correction -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix MetricFamily Filter Topology
open scoped Matrix ContDiff

theorem diagonal_chart_zero {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (d : Vec) (i j : Fin 4) :
    HasJet (fun t=>normalizedDiagMetric a c s d t 0 i j) (metricJet c s d i j) := by
  simp only [normalizedDiagMetric_zero]
  exact chart_zero h .x d i j

private theorem diagonal_deriv_lower (g h : ℝ) : deriv (fun q=>g+q*h) 0=h := by
  simp

theorem diagonal_chart_first {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (d : Vec) (i j : Fin 4) :
    HasJet (fun t=>deriv (fun q=>normalizedDiagMetric a c s d t q i j) 0) (firstTensor a.channel c s d i j) := by
  have hc : c^2+s^2=1 := by linarith [h.sin_sq,h.cos_sq]
  have hh := firstTensor_correct hc a.channel d
  rcases splitIndex i with ⟨u,rfl⟩ | ⟨u,rfl⟩ <;> rcases splitIndex j with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · have hN := (chartSchurFrame_correct h d).2
    have hl := liftRow_correct hN hh
    have hΔ := ((hl u (iBase v)).add ((hN v 0).mul (hl u 2))).add ((hN v 1).mul (hl u 3))
    change HasJet _ (diagonalHorizontal a c s d u v) at hΔ
    rw [diagonalHorizontal_zero h] at hΔ
    have hfull := (hh (iBase u) (iBase v)).sub hΔ
    have hj0 (j : Jet₂) : j-scalar 0=j := by cases j; simp [show ∀ x y : Jet₂,x-y=x.sub y from fun _ _=>rfl,Jet₂.sub,scalar]
    rw [hj0] at hfull
    apply hfull.congr_germ
    filter_upwards [rayVertical_eventually_unit h d] with t ht
    have e := congrArg (fun M : Block => M u v) (diagonal_upper_coeff a hc d t ht).1
    simp only [coeff,Matrix.of_apply,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,
      blockPolynomial,smul_zero,add_zero] at e
    have htop (k : Fin 2) : (iBase k).val<2 := k.isLt
    simp only [normalizedDiagMetric,htop,↓reduceDIte]
    refine Eq.trans ?_ e.symm
    let L := rayShift c s d t
    let H := diagonalLinear a c s d t
    change H (iBase u) (iBase v)-_ = ((0:Block)-shiftOffset (mixedEntries H) (verticalEntries H) L) u v
    simp only [shiftOffset,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_two,mixedEntries,verticalEntries,Matrix.of_apply,Matrix.zero_apply,realLiftRow,
      show iVert 0=2 from rfl,show iVert 1=3 from rfl]
    change H (iBase u) (iBase v)-((H (iBase u) (iBase v)+L u 0*H 2 (iBase v)+L u 1*H 3 (iBase v))+_+_) = _
    rw [show H 2 (iBase v)=H (iBase v) 2 from diagonalLinear_symmetric _ _ _ _ _ _ _,
        show H 3 (iBase v)=H (iBase v) 3 from diagonalLinear_symmetric _ _ _ _ _ _ _]
    dsimp only [L,H,diagonalLinear]
    ring
  all_goals
    apply (hh _ _).congr_germ
    apply Filter.Eventually.of_forall
    intro t
    have hor (k : Fin 2) : (iBase k).val<2 := k.isLt
    have ver (k : Fin 2) : ¬ (iVert k).val<2 := by simp [iVert]
    simp only [normalizedDiagMetric,hor,ver,↓reduceDIte,diagonal_deriv_lower,diagonalLinear]

def diagonalTwoJet (a : DiagonalAxis) (c s : ℝ) (d : Vec) (i j : Fin 4) :=
  let D := liftedRow (liftJet c s d) (firstTensor a.channel c s d)
  if hi : i.val<2 then
    if hj : j.val<2 then
      verticalPair (verticalInverse c s d) (fun n=>D ⟨i.val,hi⟩ (iVert n)) (fun n=>D ⟨j.val,hj⟩ (iVert n))
    else scalar 0
  else scalar 0

private theorem lower_two (g h : ℝ) : coeffAt 2 (fun q=>g+q*h)=0 := by
  have he := polynomial_coeff g h 0 0 (2:Fin 4)
  simpa only [coeffAt,mul_zero,add_zero] using he

theorem diagonal_chart_second {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (d : Vec) (i j : Fin 4) :
    HasJet (fun t=>coeffAt 2 (fun q=>normalizedDiagMetric a c s d t q i j)) (diagonalTwoJet a c s d i j) := by
  have hc : c^2+s^2=1 := by linarith [h.sin_sq,h.cos_sq]
  obtain ⟨hV,hL⟩ := chartSchurFrame_correct h d
  have hD := liftRow_correct hL (firstTensor_correct hc a.channel d)
  by_cases hi : i.val<2 <;> by_cases hj : j.val<2
  · let u : Fin 2 := ⟨i.val,hi⟩
    let v : Fin 2 := ⟨j.val,hj⟩
    have hjt := verticalPair_correct hV (fun n=>hD u (iVert n)) (fun n=>hD v (iVert n))
    simp only [diagonalTwoJet,hi,hj,↓reduceDIte]
    apply hjt.congr_germ
    filter_upwards [rayVertical_eventually_unit h d] with t ht
    have e := congrArg (fun M : Block=>M u v) (diagonal_upper_coeff a hc d t ht).2.1
    simp only [blockPolynomial,smul_zero,add_zero,coeff,Matrix.of_apply,shiftOffset,
      zero_mul,Matrix.transpose_zero,mul_zero,zero_add,sub_zero] at e
    simp only [normalizedDiagMetric,hi,hj,↓reduceDIte,coeffAt]
    refine Eq.trans ?_ e.symm
    let H := diagonalLinear a c s d t
    let L := rayShift c s d t
    let V := (rayVerticalBlock c s d t)⁻¹
    let D := mixedEntries H+L*verticalEntries H
    change realVerticalPair V (fun n=>realLiftRow L H u (iVert n)) (fun n=>realLiftRow L H v (iVert n)) = (D*V*Dᵀ) u v
    have hm (b n : Fin 2) : D b n=realLiftRow L H b (iVert n) := liftedMixedEntry L H b n
    simp only [realVerticalPair,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,hm]
    ring
  all_goals simp only [normalizedDiagMetric,diagonalTwoJet,hi,hj,↓reduceDIte,lower_two]; exact HasJet.const 0

end Petersen.Certificate.BackgroundJets
