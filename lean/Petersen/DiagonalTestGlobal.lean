import Petersen.DiagonalTestRotation
import Petersen.CertificateGlobalRay

/-! # The two diagonal normalized charts as pullbacks of the prescribed metric -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Matrix MetricFamily Perturbation BackgroundCurvature Filter Topology
open scoped Matrix Manifold

def diagonalPoint (a : DiagonalAxis) {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t : ℝ) :=
  totalMap a.axes.rotation (rayManifoldPoint h d t)

def diagonalColumn (a : DiagonalAxis) {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 4) :=
  tangentChange a.axes.rotation (rayManifoldPoint h d t) (manifoldColumn h d t i)

def diagonalBase (a : DiagonalAxis) {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 2) :=
  (diagonalColumn a h d t (iBase i)).1

def diagonalFiber (a : DiagonalAxis) {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 2) :=
  (diagonalColumn a h d t (iVert i)).2

private theorem diagonal_base_column (a : DiagonalAxis) {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 2) :
    diagonalColumn a h d t (iBase i) = (diagonalBase a h d t i,0) := by
  refine Prod.ext ?_ ?_
  · rfl
  · simp [diagonalColumn,manifoldColumn_base,tangentChange]

private theorem diagonal_fiber_column (a : DiagonalAxis) {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 2) :
    diagonalColumn a h d t (iVert i) = (0,diagonalFiber a h d t i) := by
  refine Prod.ext ?_ ?_
  · simp [diagonalColumn,manifoldColumn_vertical,tangentChange]
  · rfl

theorem diagonalColumn_ambient (a : DiagonalAxis) {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t : ℝ) (i : Fin 4) :
    Cheeger.ambientD (diagonalPoint a h d t) (diagonalColumn a h d t i) =
      ambientTotal a.axes.rotation (rayColumn c s d t i) := by
  rw [diagonalPoint,diagonalColumn,ambientD_orthogonal,ambient_manifoldColumn]

private theorem diagonal_prescribed (a : DiagonalAxis) {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t q : ℝ) (i j : Fin 4) :
    prescribed (t:=1) (by norm_num) a.amplitudes uncorrected q (diagonalPoint a h d t)
      (diagonalColumn a h d t i) (diagonalColumn a h d t j) =
      rayInitial c s d t i j + q * diagonalLinear a c s d t i j := by
  simp only [prescribed,Cheeger.totalPair,diagonalColumn_ambient]
  simp only [diagonalPoint,ambient_totalMap,rayManifoldPoint_ambient,
    metric_orthogonal,←diagonalLinear_rotated,rayInitial,realMetricRay_eq_metric h]
  cases a <;> simp [Perturbation.second,Perturbation.third,uncorrected,DiagonalAxis.amplitudes] <;> rfl

private theorem diagonal_base_block (a : DiagonalAxis) {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t q : ℝ) :
    frameBaseBlock (t:=1) a.amplitudes q (diagonalPoint a h d t) (diagonalBase a h d t) = baseConstant c s d t := by
  have hd (i : Fin 2) := congrArg Prod.fst (diagonalColumn_ambient a h d t (iBase i))
  simp only [diagonal_base_column] at hd
  ext i j
  have hc : a.amplitudes.c = 0 := by cases a <;> rfl
  simp only [frameBaseBlock,Matrix.of_apply,base,hc,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,baseRound]
  change (Cheeger.sphereDifferential _ (diagonalBase a h d t i)) ⬝ᵥ
    (Cheeger.sphereDifferential _ (diagonalBase a h d t j)) / _ = _
  have hD (k : Fin 2) : Cheeger.sphereDifferential (diagonalPoint a h d t).1 (diagonalBase a h d t k) =
      ambientMap a.axes.rotation (rayColumn c s d t (iBase k)).1 := hd k
  rw [hD,hD,ambientMap_dot]
  norm_num [baseConstant]

theorem normalizedDiagMetric_global (a : DiagonalAxis) {c s : ℝ} (h : c^2+s^2=1) (d : Vec) (t q : ℝ)
    (hn : IsUnit (rayVerticalBlock c s d t).det) (i j : Fin 4) :
    normalizedDiagMetric a c s d t q i j = assembled (t:=1) (by norm_num) a.amplitudes uncorrected q
      (diagonalPoint a h d t) (diagonalColumn a h d t i) (diagonalColumn a h d t j) := by
  let p := diagonalPoint a h d t
  let u := diagonalBase a h d t
  let v := diagonalFiber a h d t
  let G := rayInitial c s d t
  let H := diagonalLinear a c s d t
  have hm : frameMixedBlock (t:=1) (by norm_num) a.amplitudes uncorrected q p u v = mixedEntries G + q • mixedEntries H := by
    ext i j
    simpa only [diagonal_base_column,diagonal_fiber_column] using diagonal_prescribed a h d t q (iBase i) (iVert j)
  have hv (r : ℝ) : frameVerticalBlock (t:=1) (by norm_num) a.amplitudes uncorrected r p v = verticalEntries G + r • verticalEntries H := by
    ext i j
    simpa only [diagonal_fiber_column] using diagonal_prescribed a h d t r (iVert i) (iVert j)
  have hframe : IsUnit (frameRows v).det := by
    have he := hv 0
    rw [zero_smul,add_zero,frameVertical_eq] at he
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply hn.ne_zero
    change (verticalEntries G).det=0
    rw [←he,Matrix.det_mul,Matrix.det_mul,hz,zero_mul,zero_mul]
  have hbase (k : Fin 2) : (iBase k).val<2 := k.isLt
  have hver (k : Fin 2) : ¬ (iVert k).val<2 := by simp [iVert]
  rcases splitIndex i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases splitIndex j with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simp only [normalizedDiagMetric,hbase,↓reduceDIte,diagonal_base_column]
    have he := global_upper_in_frame (t:=1) (by norm_num) a.amplitudes uncorrected q p u v hframe i j
    rw [hm,hv,diagonal_base_block] at he
    exact he
  · simp only [normalizedDiagMetric,hbase,hver,↓reduceDIte]
    rw [←diagonal_prescribed a h d t q,diagonal_base_column,diagonal_fiber_column]
    exact global_mixed_in_frame (t:=1) (by norm_num) a.amplitudes uncorrected q p u v i j
  · simp only [normalizedDiagMetric,hver,↓reduceDIte]
    rw [rayInitial_symmetric h d t (iVert i),diagonalLinear_symmetric a c s d t (iVert i),
      ←diagonal_prescribed a h d t q,diagonal_base_column,diagonal_fiber_column]
    exact global_mixed_rev_in_frame (t:=1) (by norm_num) a.amplitudes uncorrected q p u v j i
  · simp only [normalizedDiagMetric,hver,↓reduceDIte]
    rw [←diagonal_prescribed a h d t q,diagonal_fiber_column,diagonal_fiber_column]
    exact global_vertical_in_frame (t:=1) (by norm_num) a.amplitudes uncorrected q p v i j

end Petersen.Certificate.BackgroundJets
