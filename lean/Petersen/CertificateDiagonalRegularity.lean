import Petersen.CertificateDiagonalChart
import Petersen.CertificateMetricCurvature
import Petersen.CertificateRiemannExtension

/-! # Joint smoothness of the normalized diagonal curvature tests -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix Filter Topology MetricFamily RayDerivatives
open scoped ContDiff Matrix

def diagonalVertical (a : DiagonalAxis) (c s : ℝ) (d : Vec) (q : ℝ) :=
  rayVerticalBlock c s d 0+q • verticalEntries (diagonalLinear a c s d 0)

theorem diagonal_joint_at {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (d : Vec) (q : ℝ)
    (hd : (diagonalVertical a c s d q).det ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun p : RaySpace=>normalizedDiagMetric a c s d p.1 p.2 i j) (0,q) := by
  have hc : c^2+s^2=1 := by linarith [h.cos_sq,h.sin_sq]
  have hn : 4-c*c ≠ 0 := by nlinarith [h.cos_sq,h.pos]
  have first {F : ℝ → ℝ} (hf : RegularRay F) : ContDiffAt ℝ ∞ (fun p : RaySpace=>F p.1) (0,q) :=
    hf.comp (f:=Prod.fst) (0,q) contDiffAt_fst
  have hh (u v : Fin 4) : ContDiffAt ℝ ∞ (fun p : RaySpace=>rayInitial c s d p.1 u v+
      p.2*diagonalLinear a c s d p.1 u v) (0,q) :=
    (first (metricJet_correct (s:=s) hn d u v).smoothAt).add
      (contDiffAt_snd.mul (first (firstTensor_correct hc a.channel d u v).smoothAt))
  have hbcol (u : Fin 2) (r : Fin 3) : RegularRay (fun t=>(rayColumn c s d t (iBase u)).1 r) := by
    fin_cases u
    · exact (sample_jets 1 0 (d 0) (d 1) r).2.1.smoothAt
    · exact (sample_jets 1 0 (d 0) (d 1) r).2.2.smoothAt
  have hA (u v : Fin 2) : ContDiffAt ℝ ∞ (fun p : RaySpace=>baseConstant c s d p.1 u v) (0,q) := by
    apply first (F:=fun t=>baseConstant c s d t u v)
    simp only [baseConstant,Matrix.of_apply,Matrix.vec3_dotProduct]
    exact ((((hbcol u 0).mul (hbcol v 0)).add ((hbcol u 1).mul (hbcol v 1))).add
      ((hbcol u 2).mul (hbcol v 2))).div_const _
  let B (p : RaySpace) := mixedEntries (rayInitial c s d p.1)+p.2 • mixedEntries (diagonalLinear a c s d p.1)
  let C (p : RaySpace) := verticalEntries (rayInitial c s d p.1)+p.2 • verticalEntries (diagonalLinear a c s d p.1)
  have hB (n m : Fin 2) : ContDiffAt ℝ ∞ (fun p=>B p n m) (0,q) := hh _ _
  have hC (n m : Fin 2) : ContDiffAt ℝ ∞ (fun p=>C p n m) (0,q) := hh _ _
  have hdet : ContDiffAt ℝ ∞ (fun p=>(C p).det) (0,q) := by
    simp only [Matrix.det_fin_two]
    exact ((hC 0 0).mul (hC 1 1)).sub ((hC 0 1).mul (hC 1 0))
  have hI (n m) : ContDiffAt ℝ ∞ (fun p=>(C p)⁻¹ n m) (0,q) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul,
      Matrix.adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_one,Matrix.submatrix_apply]
    exact (hdet.inv hd).mul (contDiffAt_const.mul (hC _ _))
  have hu (u v : Fin 2) : ContDiffAt ℝ ∞
      (fun p=>Schur.upperBlock (baseConstant c s d p.1) (B p) (C p) u v) (0,q) := by
    simp only [Schur.upperBlock,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
    repeat' first | exact hA _ _ | exact hB _ _ | exact hI _ _ | apply ContDiffAt.add | apply ContDiffAt.mul
  unfold normalizedDiagMetric
  by_cases hi : i.val<2 <;> by_cases hj : j.val<2 <;> simp only [hi,hj,↓reduceDIte]
  · exact hu _ _
  all_goals exact hh _ _

theorem diagonal_determinant_near {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (d : Vec) :
    ∀ᶠ q in 𝓝 0,(diagonalVertical a c s d q).det ≠ 0 := by
  have hc : ContinuousAt (fun q=>(diagonalVertical a c s d q).det) 0 := by
    simp only [diagonalVertical,Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; fun_prop
  apply hc.eventually_ne
  simpa [diagonalVertical] using (rayVertical_eventually_unit h d).self_of_nhds.ne_zero

theorem diagonal_joint {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) : JointRay (normalizedDiagMetric a c s) :=
  fun d i j=>diagonal_joint_at h a d 0 (diagonal_determinant_near h a d).self_of_nhds i j

/-- The diagonal curvature test has an honest smooth representative on one
fixed deformation interval, simultaneously in every Taylor order. -/
theorem diagonal_curvature_extension {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) (i j k l : Fin 4) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 0] fun q=>metricCurvature (normalizedDiagMetric a c s) q i j k l := by
  let F := normalizedDiagMetric a c s
  have hs (d : Vec) (i j : Fin 4) (n : ℕ) : SmoothNear (fun q=>coeffAt n (fun t=>F d t q i j)) :=
    (diagonal_determinant_near h a d).mono fun q hq=>
      (spatial_smooth (diagonal_joint_at h a d q hq i j) n).div_const _
  have hm (i j : Fin 4) : SmoothNear (fun q=>centerGram F q i j) := by
    have he : (fun q=>centerGram F q i j) = (fun q=>coeffAt 0 (fun t=>F 0 t q i j)) := by simp [centerGram]
    rw [he]
    exact hs _ _ _ _
  have hd : ContinuousAt (fun q=>(centerGram F q).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp (continuousAt_pi.mpr fun i=>continuousAt_pi.mpr fun j=>(hm i j).self_of_nhds.continuousAt)
  have hz : centerGram F 0=rayMatrix .x c s 0 := Matrix.ext fun i j=>normalizedDiagMetric_zero a c s 0 0 i j
  have hinv (i j : Fin 4) : SmoothNear (fun q=>(centerGram F q)⁻¹ i j) := by
    have hall := eventually_all.mpr fun i=>eventually_all.mpr (hm i)
    filter_upwards [hd.eventually_ne (hz ▸ (rayMatrix_unit h .x).ne_zero),hall] with q hq hh
    exact matrixInverse_smoothAt hh hq i j
  have hg (i j k : Fin 4) : SmoothNear (fun q=>BackgroundCurvature.jetGamma (spatialJet F q) i j k) :=
    (((hs _ _ _ 1).add (hs _ _ _ 1)).sub (hs _ _ _ 1)).div_const _
  have hh (i j k l : Fin 4) : SmoothNear (fun q=>BackgroundCurvature.jetH (spatialJet F q) i j k l) :=
    ((hs _ _ _ 2).sub (hs _ _ _ 2)).sub (hs _ _ _ 2)
  have hP : SmoothNear (fun q=>principalJet (spatialJet F q) i j k l) :=
    ((((hh _ _ _ _).add (hh _ _ _ _)).sub (hh _ _ _ _)).sub (hh _ _ _ _)).div_const _
  exact smoothNear_extension (hP.add (smoothNear_sum fun i'=>smoothNear_sum fun j'=>(hinv i' j').mul
    (((hg _ _ _).mul (hg _ _ _)).sub ((hg _ _ _).mul (hg _ _ _)))))

end Petersen.Certificate.BackgroundJets
