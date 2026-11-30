import Petersen.CertificateRaySmooth
import Petersen.CertificateFirstHorizontal

/-! # The constant and linear deformation jets of the chart metric -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix MetricFamily Filter Topology
open scoped Matrix ContDiff

theorem chart_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (d : Vec) (i j : Fin 4) :
    HasJet (fun t=>chartSchurMetric ax c s d t 0 i j) (metricJet c s d i j) := by
  have hc : c^2+s^2=1 := by linarith [h.cos_sq,h.sin_sq]
  have hn : 4-c*c ≠ 0 := by nlinarith [h.cos_sq,h.pos]
  apply (metricJet_correct hn d i j).congr_germ
  filter_upwards [rayVertical_eventually_unit h d] with t ht
  have he : chartSchurMetric ax c s d t 0 i j = chartSchurMetric .x c s d t 0 i j := by
    simp [chartSchurMetric,blockPolynomial_zero]
  rw [he,chartSchurMetric_x_global hc d t 0 ht,assembled_zero,Cheeger.totalMetric_inner,
    Cheeger.totalPair,rayManifoldPoint_ambient,ambient_manifoldColumn,ambient_manifoldColumn,realMetricRay_eq_metric hc]
  rfl

theorem chart_first {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (d : Vec) (i j : Fin 4) :
    HasJet (fun t=>deriv (fun q=>chartSchurMetric ax c s d t q i j) 0) (firstTensor ax.channel c s d i j) := by
  have hc : c^2+s^2=1 := by linarith [h.cos_sq,h.sin_sq]
  have hh := firstTensor_correct hc ax.channel d
  have hH (i j) := hh i j
  rcases splitIndex i with ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> rcases splitIndex j with ⟨b,rfl⟩ | ⟨b,rfl⟩
  · have hN := (chartSchurFrame_correct h d).2
    have hl := liftRow_correct hN hh
    have hm (a : Fin 2) (t : ℝ) := momentum_z_base (rayPoint c s d t) (rayColumn c s d t (iBase a))
      (by fin_cases a <;> rfl)
    have hβ := (((HasJet.const (1/16)).mul (rayMomentaJet c s d (iBase a) 2)).mul (rayMomentaJet c s d (iBase b) 2))
    let base t := (1/16)*Background.momentum (rayPoint c s d t) (rayColumn c s d t (iBase a)) 2*
      Background.momentum (rayPoint c s d t) (rayColumn c s d t (iBase b)) 2
    have hb t : base t=baseLinear c s d t a b := by simp [base,baseLinear,hm]; ring
    have hΔ := hβ.sub (((hl a (iBase b)).add ((hN b 0).mul (hl a 2))).add ((hN b 1).mul (hl a 3)))
    have hzero : firstHorizontalDifference ax c s d a b = scalar 0 := firstHorizontalDifference_zero h _ _ _ _
    change HasJet _ (firstHorizontalDifference ax c s d a b) at hΔ
    rw [hzero] at hΔ
    have hfull := (hh (iBase a) (iBase b)).add hΔ
    have hj0 (v : Jet₂) : v+scalar 0=v := by cases v; simp [show ∀ a b : Jet₂,a+b=a.add b from fun _ _=>rfl,Jet₂.add,scalar]
    rw [hj0] at hfull
    apply hfull.congr_germ
    filter_upwards [rayVertical_eventually_unit h d] with t ht
    have e := congrArg (fun M : Block => M a b) (upper_coeff ax hc d t ht).1
    simp only [coeff,Matrix.of_apply,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] at e
    have htop (k : Fin 2) : (iBase k).val<2 := k.isLt
    simp only [chartSchurMetric,htop,↓reduceDIte]
    refine Eq.trans ?_ e.symm
    let L := rayShift c s d t
    let H := rayLinear ax c s d t
    change H (iBase a) (iBase b)+(base t-_) = (baseLinear c s d t - shiftOffset (mixedEntries H) (verticalEntries H) L) a b
    rw [hb]
    simp only [shiftOffset,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
      Fin.sum_univ_two,mixedEntries,verticalEntries,Matrix.of_apply,realLiftRow,
      show iVert 0=2 from rfl,show iVert 1=3 from rfl]
    change H (iBase a) (iBase b) + (_-((H (iBase a) (iBase b)+L a 0*H 2 (iBase b)+L a 1*H 3 (iBase b))+_+_)) = _
    rw [show H 2 (iBase b)=H (iBase b) 2 from rayLinear_symmetric _ _ _ _ _ _ _,
      show H 3 (iBase b)=H (iBase b) 3 from rayLinear_symmetric _ _ _ _ _ _ _]
    dsimp only [H,L,rayLinear]
    ring
  all_goals
    apply (hh _ _).congr_germ
    apply Filter.Eventually.of_forall
    intro t
    have hor (k : Fin 2) : (iBase k).val<2 := k.isLt
    have ver (k : Fin 2) : ¬ (iVert k).val<2 := by simp [iVert]
    simp only [chartSchurMetric,hor,ver,↓reduceDIte]
    symm
    have der (G H K : ℝ) : deriv (fun q=>G+q*H+q^2*K) 0=H := by
      have hp := polynomial_coeff G H K 0 (1:Fin 4)
      simpa only [mul_zero,add_zero,show (1:Fin 4).val=1 from rfl,iteratedDeriv_one,
        Nat.factorial_one,Nat.cast_one,div_one] using hp
    exact der _ _ _

end Petersen.Certificate.BackgroundJets
