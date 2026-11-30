import Petersen.GaugeComparisonRegularity

/-! # Joint regularity of coordinate curvature in the parameter, point, and plane -/

noncomputable section
namespace Petersen.GaugeComparison
open Matrix
open scoped ContDiff
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem matrix_inv_entry_smoothAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : P → Matrix ι ι ℝ} (hm : ∀ i j, ContDiff ℝ ∞ (fun p => M p i j)) (p : P)
    (hd : (M p).det ≠ 0) (i j : ι) : ContDiffAt ℝ ∞ (fun x => (M x)⁻¹ i j) p := by
  have det' {A : P → Matrix ι ι ℝ} (h : ∀ k l, ContDiff ℝ ∞ (fun x => A x k l)) :
      ContDiff ℝ ∞ (fun x => (A x).det) := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun k _ => h (σ k) k)
  have ha : ContDiff ℝ ∞ (fun x => (M x).adjugate i j) := by
    simp only [Matrix.adjugate_apply]
    apply det'
    intro k l
    by_cases h : k = j
    · subst k
      simpa only [Matrix.updateRow_self] using (contDiff_const (c := (Pi.single (M := fun _ : ι => ℝ) i 1) l))
    · simpa only [Matrix.updateRow_ne h] using hm k l
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
  exact ((det' hm).contDiffAt.inv hd).mul ha.contDiffAt

def parameterSlice {A : Type*} (G : A × E₄ → Form) (a : A) : ChartTensor :=
  fun x v w => G (a,x) v w

/-- Evaluation of curvature at a moving point and on moving tangent vectors
is smooth wherever the Gram matrix of the coordinate metric is invertible. -/
theorem curvature_parameters {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : A × E₄ → Form} (hg : ContDiff ℝ ∞ G) {s : P → A} {x a b : P → E₄}
    (hs : ContDiff ℝ ∞ s) (hx : ContDiff ℝ ∞ x) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (p : P) (hn : (metricMatrix (parameterSlice G (s p)) (x p)).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => coordinateCurvature (parameterSlice G (s z)) (x z) (a z) (b z)) p  := by
  let spatial (a : A) (x : E₄) := G (a,x)
  have hsp (a : A) : ContDiff ℝ ∞ (spatial a) := hg.comp (contDiff_const.prodMk contDiff_id)
  let D (u : A × E₄) := fderiv ℝ (spatial u.1) u.2
  let H (u : A × E₄) := fderiv ℝ (fderiv ℝ (spatial u.1)) u.2
  have hD : ContDiff ℝ ∞ D := by
    apply ContDiff.fderiv (f := fun (u : A × E₄) y => G (u.1,y)) (g := Prod.snd)
    · exact hg.comp (contDiff_fst.fst.prodMk contDiff_snd)
    · exact contDiff_snd
    · simp
  have hH : ContDiff ℝ ∞ H := by
    apply ContDiff.fderiv (f := fun (u : A × E₄) y => D (u.1,y)) (g := Prod.snd)
    · exact hD.comp (contDiff_fst.fst.prodMk contDiff_snd)
    · exact contDiff_snd
    · simp
  have h₁ {v w y : P → E₄} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hy : ContDiff ℝ ∞ y) :
      ContDiff ℝ ∞ (fun z => D (s z,x z) (v z) (w z) (y z)) :=
    ((((hD.comp (hs.prodMk hx)).clm_apply (F := E₄) (G := Form) hv).clm_apply hw).clm_apply hy)
  have h₂ {v w y k : P → E₄} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hy : ContDiff ℝ ∞ y)
      (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (fun z => H (s z,x z) (v z) (w z) (y z) (k z)) :=
    (((((hH.comp (hs.prodMk hx)).clm_apply (F := E₄) (G := E₄ →L[ℝ] Form) hv).clm_apply
      (F := E₄) (G := Form) hw).clm_apply hy).clm_apply hk)
  have hΓ {v w y : P → E₄} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (hy : ContDiff ℝ ∞ y) :
      ContDiff ℝ ∞ (fun z => christoffel (parameterSlice G (s z)) (x z) (v z) (w z) (y z)) := by
    change ContDiff ℝ ∞ (fun z => (direction _ (fun u => spatial (s z) u _ _) (x z) +
      direction _ (fun u => spatial (s z) u _ _) (x z) -
      direction _ (fun u => spatial (s z) u _ _) (x z))/2)
    simp_rw [direction_entry (hsp _)]
    exact (((h₁ hv hw hy).add (h₁ hw hv hy)).sub (h₁ hy hv hw)).div_const 2
  have hpr : ContDiff ℝ ∞ (fun z => principalCurvature (parameterSlice G (s z)) (x z) (a z) (b z)) := by
    change ContDiff ℝ ∞ (fun z => direction _ (direction _ (fun u => spatial (s z) u _ _)) (x z) -
      (direction _ (direction _ (fun u => spatial (s z) u _ _)) (x z) +
       direction _ (direction _ (fun u => spatial (s z) u _ _)) (x z))/2)
    simp_rw [direction₂_entry (hsp _)]
    exact (h₂ ha hb ha hb).sub (((h₂ ha ha hb hb).add (h₂ hb hb ha ha)).div_const 2)
  have hM (i j) : ContDiff ℝ ∞ (fun z => metricMatrix (parameterSlice G (s z)) (x z) i j) :=
    (((hg.comp (hs.prodMk hx)).clm_apply contDiff_const).clm_apply contDiff_const)
  apply hpr.contDiffAt.add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_)
  exact (matrix_inv_entry_smoothAt hM p hn i j).mul
    ((((hΓ ha hb contDiff_const).mul (hΓ ha hb contDiff_const)).sub
      ((hΓ ha ha contDiff_const).mul (hΓ hb hb contDiff_const))).contDiffAt)

/-- Evaluation of curvature at a moving point and on moving tangent vectors
is smooth wherever the Gram matrix of the coordinate metric is invertible. -/
theorem curvature_joint {G : Family} (hg : ContDiff ℝ ∞ G) {s : P → ℝ} {x a b : P → E₄}
    (hs : ContDiff ℝ ∞ s) (hx : ContDiff ℝ ∞ x) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (p : P) (hn : (metricMatrix (slice G (s p)) (x p)).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => coordinateCurvature (slice G (s z)) (x z) (a z) (b z)) p  :=
  curvature_parameters hg hs hx ha hb p hn

end Petersen.GaugeComparison
