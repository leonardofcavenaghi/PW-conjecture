import Petersen.CertificateGlobalRay
import Petersen.CertificateMixedDerivatives

/-! # Joint regularity of the coordinate metric in position and deformation -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix Filter Topology RayDerivatives
open scoped ContDiff

theorem HasJet.smoothAt {F : ℝ → ℝ} {a : Jet₂} (h : HasJet F a) : ContDiffAt ℝ ∞ F 0 := by
  obtain ⟨v,rfl,_⟩ := h
  exact v.property

theorem HasJet.derivatives {F : ℝ → ℝ} {a : Jet₂} (h : HasJet F a) :
    F 0=a.value ∧ deriv F 0=a.linear ∧ iteratedDeriv 2 F 0/2=a.quadratic := by
  obtain ⟨v,rfl,rfl⟩ := h
  simp [ofSmooth,iteratedDeriv_one]

private theorem baseColumn_smooth (c s : ℝ) (d : Vec) (i : Fin 2) (r : Fin 3) :
    ContDiffAt ℝ ∞ (fun t => (rayColumn c s d t (iBase i)).1 r) 0 := by
  fin_cases i
  · exact (sample_jets 1 0 (d 0) (d 1) r).2.1.smoothAt
  · exact (sample_jets 1 0 (d 0) (d 1) r).2.2.smoothAt

private theorem baseConstant_smooth (c s : ℝ) (d : Vec) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun t=>baseConstant c s d t i j) 0 := by
  simp only [baseConstant,Matrix.of_apply,Matrix.vec3_dotProduct]
  let hu := baseColumn_smooth c s d
  exact ((((hu i 0).mul (hu j 0)).add ((hu i 1).mul (hu j 1))).add ((hu i 2).mul (hu j 2))).div_const _

private theorem baseLinear_smooth (c s : ℝ) (d : Vec) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun t=>baseLinear c s d t i j) 0 := by
  have hm (i : Fin 2) (t : ℝ) :=
    momentum_z_base (rayPoint c s d t) (rayColumn c s d t (iBase i)) (by fin_cases i <;> rfl)
  simp only [baseLinear,Matrix.of_apply,← hm]
  exact (((rayMomentaJet c s d (iBase i) 2).smoothAt).mul
    (rayMomentaJet c s d (iBase j) 2).smoothAt).div_const _

private theorem baseQuadratic_smooth (c s : ℝ) (d : Vec) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun t=>baseQuadratic c s d t i j) 0 := by
  have hp := (firstPointJet d 2).smoothAt
  have hm (k : Fin 2) := (rayMomentaJet c s d (iBase k) 2).smoothAt
  exact (((contDiffAt_const.mul (contDiffAt_const.sub (hp.mul hp))).mul (hm i)).mul (hm j))

private def Regular (F : ℝ → Block) := ∀ i j, ContDiffAt ℝ ∞ (fun t=>F t i j) 0

private theorem onFirst {q : ℝ} {F : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ F 0) :
    ContDiffAt ℝ ∞ (fun p : RaySpace=>F p.1) (0,q) := hf.comp (f:=Prod.fst) (0,q) contDiffAt_fst

private theorem polyParam {q : ℝ} {A B C : ℝ → Block} (ha : Regular A) (hb : Regular B) (hc : Regular C)
    (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun p : RaySpace => blockPolynomial (A p.1) (B p.1) (C p.1) p.2 i j) (0,q) := by
  exact (onFirst (ha i j)).add (contDiffAt_snd.mul (onFirst (hb i j)))
    |>.add ((contDiffAt_snd.pow 2).mul (onFirst (hc i j)))

def chartVertical (ax : Axis) (c s : ℝ) (d : Vec) (q : ℝ) :=
  blockPolynomial (verticalEntries (rayInitial c s d 0)) (verticalEntries (rayLinear ax c s d 0))
    (verticalEntries (rayQuadratic ax c s d 0)) q

theorem chartSchurMetric_joint_at {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (d : Vec) (q : ℝ)
    (hdet : (chartVertical ax c s d q).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun p : RaySpace => chartSchurMetric ax c s d p.1 p.2 i j) (0,q) := by
  have hc : c^2+s^2=1 := by linarith [h.cos_sq,h.sin_sq]
  have hn : 4-c*c ≠ 0 := by nlinarith [h.cos_sq,h.pos]
  have hg i j := (metricJet_correct (s:=s) hn d i j).smoothAt
  have hH i j := (firstTensor_correct hc ax.channel d i j).smoothAt
  have hK i j := (prescribedAxis_correct hc ax d i j).smoothAt
  let A (p : RaySpace) := blockPolynomial (baseConstant c s d p.1) (baseLinear c s d p.1)
    (baseQuadratic c s d p.1) p.2
  let B (p : RaySpace) := blockPolynomial (mixedEntries (rayInitial c s d p.1))
    (mixedEntries (rayLinear ax c s d p.1)) (mixedEntries (rayQuadratic ax c s d p.1)) p.2
  let C (p : RaySpace) := blockPolynomial (verticalEntries (rayInitial c s d p.1))
    (verticalEntries (rayLinear ax c s d p.1)) (verticalEntries (rayQuadratic ax c s d p.1)) p.2
  have hA (n m) : ContDiffAt ℝ ∞ (fun p => A p n m) (0,q) := polyParam
    (baseConstant_smooth c s d) (baseLinear_smooth c s d) (baseQuadratic_smooth c s d) _ _
  have hB (n m) : ContDiffAt ℝ ∞ (fun p => B p n m) (0,q) := polyParam
    (fun i j=>hg (iBase i) (iVert j)) (fun i j=>hH (iBase i) (iVert j)) (fun i j=>hK (iBase i) (iVert j)) _ _
  have hC (n m) : ContDiffAt ℝ ∞ (fun p => C p n m) (0,q) := polyParam
    (fun i j=>hg (iVert i) (iVert j)) (fun i j=>hH (iVert i) (iVert j)) (fun i j=>hK (iVert i) (iVert j)) _ _
  have hd : ContDiffAt ℝ ∞ (fun p=>(C p).det) (0,q) := by
    simp only [Matrix.det_fin_two]; exact ((hC 0 0).mul (hC 1 1)).sub ((hC 0 1).mul (hC 1 0))
  have hI (n m) : ContDiffAt ℝ ∞ (fun p=>(C p)⁻¹ n m) (0,q) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul,
      Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_one,Matrix.submatrix_apply]
    exact (hd.inv hdet).mul (contDiffAt_const.mul (hC _ _))
  have hu (a b) : ContDiffAt ℝ ∞ (fun p=>Schur.upperBlock (A p) (B p) (C p) a b) (0,q) := by
    simp only [Schur.upperBlock,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
    repeat' first
      | exact hA _ _ | exact hB _ _ | exact hI _ _ | apply ContDiffAt.add | apply ContDiffAt.mul
  have hl : ContDiffAt ℝ ∞ (fun p : RaySpace=>rayInitial c s d p.1 i j + p.2*rayLinear ax c s d p.1 i j +
      p.2^2*rayQuadratic ax c s d p.1 i j) (0,q) :=
    ((onFirst (hg i j)).add (contDiffAt_snd.mul (onFirst (hH i j)))).add
      ((contDiffAt_snd.pow 2).mul (onFirst (hK i j)))
  unfold chartSchurMetric
  by_cases hi : i.val<2 <;> by_cases hj : j.val<2 <;> simp only [hi,hj,↓reduceDIte]
  · exact hu _ _
  all_goals exact hl

theorem chartVertical_zero {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (d : Vec) :
    (chartVertical ax c s d 0).det ≠ 0 := by
  simpa only [chartVertical,blockPolynomial_zero] using (rayVertical_eventually_unit h d).self_of_nhds.ne_zero

theorem chartSchurMetric_joint {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) (d : Vec) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun p : RaySpace => chartSchurMetric ax c s d p.1 p.2 i j) (0,0) :=
  chartSchurMetric_joint_at h ax d 0 (chartVertical_zero h ax d) i j

end Petersen.Certificate.BackgroundJets
