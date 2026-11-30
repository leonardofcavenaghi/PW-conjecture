import Petersen.CertificateCubic
import Petersen.ReducedJets
import Petersen.HessianBound
import Petersen.CheegerCurvatureEntries

/-! # Contraction of curvature with the moving graph bivector

For the optimizing displacement the two graph vectors depend linearly on
the deformation parameter. Their wedge has degrees zero, one and two.
This calculation keeps the quadratic wedge term in both Taylor coefficients.
-/

noncomputable section
open PowerSeries
namespace Petersen.Certificate.BackgroundJets
abbrev CurvatureSeries := Fin 4 → Fin 4 → Fin 4 → Fin 4 → PowerSeries ℝ

/-- The paper's oriented bivectors, in the order of the constant,
four linear, and one quadratic terms. -/
def movingPair : Fin 6 → Fin 4 × Fin 4 := ![(0,2),(1,2),(3,2),(0,1),(0,3),(1,3)]
def movingDegree : Fin 6 → ℕ := ![0,1,1,1,1,2]
def movingWeight (w : Vec) : Fin 6 → ℝ :=
  ![1,w 0,w 1,w 2,w 3,w 0*w 3-w 1*w 2]

/-- Each coordinate is the corresponding signed two-by-two minor of the
actual pair of graph vectors. In particular the pair (3,2) is oriented. -/
theorem graph_minor (w : Vec) (t : ℝ) (i : Fin 6) :
    let x : Vec := ![1,t*w 0,0,t*w 1]
    let y : Vec := ![0,t*w 2,1,t*w 3]
    CheegerCurvature.area x y (movingPair i).1 (movingPair i).2 =
      t^(movingDegree i)*movingWeight w i := by
  fin_cases i <;> simp [CheegerCurvature.area,movingPair,movingDegree,movingWeight]; ring

/-- The curvature contraction along the linear graph, with entries given
by their Taylor series in the deformation parameter. -/
def movingContraction (R : CurvatureSeries) (w : Vec) : PowerSeries ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    X^(movingDegree i+movingDegree j) *
      (C (movingWeight w i*movingWeight w j) *
        R (movingPair i).1 (movingPair i).2 (movingPair j).1 (movingPair j).2)

def component (R : CurvatureSeries) (n : ℕ) (i j k l : Fin 4) : ℝ :=
  coeff n (R i j k l)

private theorem coeff_move (n d : ℕ) (a : ℝ) (F : PowerSeries ℝ) :
    coeff n (X^d * (C a * F)) = if d ≤ n then a*coeff (n-d) F else 0 := by
  rw [coeff_X_pow_mul']
  split <;> simp_all

/-- The cubic coefficient of the full moving contraction, including the
background cross term between the linear and quadratic wedge components. -/
theorem movingContraction_third (R : CurvatureSeries)
    (hsym : ∀ i j k l, R i j k l = R k l i j) (p : PlaneVariation) :
    4 * coeff 3 (movingContraction R p.displacement) =
      third p (component R 3 0 2 0 2)
        (fun i => component R 2 0 2 (graphPairs i).1 (graphPairs i).2)
        (fun i j => component R 1 (graphPairs i).1 (graphPairs i).2 (graphPairs j).1 (graphPairs j).2)
        (component R 1 0 2 1 3 + dot p.displacement (fun i =>
          component R 0 1 3 (graphPairs i).1 (graphPairs i).2)) := by
  simp only [movingContraction,map_sum,coeff_move,third,dot,component]
  simp [Fin.sum_univ_succ,movingDegree,movingWeight,movingPair,graphPairs,hsym]
  ring

/-- The quadratic term before the optimizing displacement equation is used. -/
theorem movingContraction_second (R : CurvatureSeries)
    (hsym : ∀ i j k l, R i j k l = R k l i j) (w : Vec) :
    coeff 2 (movingContraction R w) = component R 2 0 2 0 2 +
      2 * dot (fun i => component R 1 0 2 (graphPairs i).1 (graphPairs i).2) w +
      dot w (fun i => dot (fun j => component R 0 (graphPairs i).1 (graphPairs i).2
        (graphPairs j).1 (graphPairs j).2) w) + 2*(w 0*w 3-w 1*w 2)*component R 0 0 2 1 3 := by
  simp only [movingContraction,map_sum,coeff_move,dot,component]
  simp [Fin.sum_univ_succ,movingDegree,movingWeight,movingPair,graphPairs,hsym]
  ring

open Filter Topology
open scoped ContDiff
private def parameterGerm : smoothAtZero := ⟨id,show ContDiffAt ℝ ∞ (id : ℝ → ℝ) 0 from contDiffAt_id⟩
private def constantGerm (a : ℝ) : smoothAtZero := ⟨fun _ => a,show ContDiffAt ℝ ∞ (fun _ : ℝ => a) 0 from contDiffAt_const⟩

private theorem taylor_parameter : taylor parameterGerm = X := by
  ext n
  rw [taylor_coeff,coeff_X]
  obtain _|_|n := n <;> simp [parameterGerm,iteratedDeriv_id]

private theorem taylor_constant (a : ℝ) : taylor (constantGerm a) = C a := by
  ext n
  rw [taylor_coeff,coeff_C]
  cases n <;> simp [constantGerm,iteratedDeriv_const]

abbrev CurvatureGerms := Fin 4 → Fin 4 → Fin 4 → Fin 4 → smoothAtZero

/-- Real curvature on the graph, contracted in ascending wedge coordinates
with the same orientation as the intrinsic Riemann formula. -/
def graphNumerator (F : CurvatureGerms) (w : Vec) (t : ℝ) : ℝ :=
  let x : Vec := ![1,t*w 0,0,t*w 1]
  let y : Vec := ![0,t*w 2,1,t*w 3]
  let P := CheegerCurvature.pairs
  ∑ i : Fin 6, ∑ j : Fin 6, CheegerCurvature.area x y (P i).1 (P i).2 *
    CheegerCurvature.area x y (P j).1 (P j).2 * (F (P i).1 (P i).2 (P j).1 (P j).2).val t

/-- The formal expansion computes the factorial-normalized derivatives of
the real moving curvature, with both occurrences of the reversed pair
(3,2) accounted for by alternation of the Riemann components. -/
theorem coeff_movingContraction (F : CurvatureGerms) (w : Vec)
    (h₁ : ∀ k l, F 3 2 k l = -F 2 3 k l) (h₂ : ∀ i j, F i j 3 2 = -F i j 2 3)
    (n : ℕ) : coeff n (movingContraction (fun i j k l => taylor (F i j k l)) w) =
      iteratedDeriv n (graphNumerator F w) 0 / n.factorial := by
  let S : smoothAtZero := ∑ i : Fin 6, ∑ j : Fin 6,
    parameterGerm^(movingDegree i+movingDegree j) *
      (constantGerm (movingWeight w i*movingWeight w j) *
        F (movingPair i).1 (movingPair i).2 (movingPair j).1 (movingPair j).2)
  have hT : taylor S = movingContraction (fun i j k l => taylor (F i j k l)) w := by
    simp [S,movingContraction,taylor_parameter,taylor_constant]
  have he : S.val = graphNumerator F w := by
    funext t
    let ev := (Pi.evalRingHom (fun _ : ℝ => ℝ) t).comp smoothAtZero.subtype
    change ev S = _
    simp only [S,map_sum,map_pow,map_mul]
    simp [graphNumerator,CheegerCurvature.pairs,CheegerCurvature.area,Fin.sum_univ_succ,
      movingDegree,movingWeight,movingPair,h₁,h₂,ev,parameterGerm,constantGerm]
    ring
  rw [← hT,taylor_coeff,he]

/-- Any true stationary normal graph has the same cubic coefficient as the
straight-line graph used by the curvature certificate. -/
theorem stationary_cubic_contraction {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u)
    {φ : ℝ → Vec} (hφ : ContDiffAt ℝ 4 φ 0) (h₀ : φ 0 = 0)
    (hs : ∀ᶠ t in 𝓝 0, fderiv ℝ (fun z => u (t,z)) (φ t) = 0)
    (p : PlaneVariation) (hd : deriv φ 0 = p.displacement)
    (F : CurvatureGerms) (h₁ : ∀ k l, F 3 2 k l = -F 2 3 k l) (h₂ : ∀ i j, F i j 3 2 = -F i j 2 3)
    (he : (fun t => u (t,t • p.displacement)) =ᶠ[𝓝 0] graphNumerator F p.displacement) :
    4 * (iteratedDeriv 3 (fun t => u (t,φ t)) 0 / 6) =
      4 * coeff 3 (movingContraction (fun i j k l => taylor (F i j k l)) p.displacement) := by
  have hjet := reduced_jets_on_line_at hu hφ hs 3 (by decide)
  rw [h₀,hd] at hjet
  simp only [zero_add] at hjet
  rw [← hjet,he.iteratedDeriv_eq 3,coeff_movingContraction F _ h₁ h₂]
  norm_num

/-- The quadratic wedge correction as a matrix on the four graph
directions. The two off-diagonal signs come from the determinant. -/
def movingMatrix (R : CurvatureSeries) (i j : Fin 4) : ℝ :=
  let r := component R 0 (graphPairs i).1 (graphPairs i).2 (graphPairs j).1 (graphPairs j).2
  let e := component R 0 0 2 1 3
  if (i=0 ∧ j=3) ∨ (i=3 ∧ j=0) then r+e
  else if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) then r-e else r

def movingLinear (R : CurvatureSeries) (i : Fin 4) : ℝ :=
  2 * component R 1 0 2 (graphPairs i).1 (graphPairs i).2

theorem moving_objective (R : CurvatureSeries) (hsym : ∀ i j k l, R i j k l = R k l i j)
    (w w₀ : Vec) :
    4 * coeff 2 (movingContraction R w) =
      objective (movingMatrix R) ⟨movingLinear R,w₀,component R 2 0 2 0 2⟩ w := by
  rw [movingContraction_second R hsym]
  simp [objective,movingMatrix,movingLinear,dot]
  ring

/-- The optimizer in the certificate is the derivative of the true smooth
minimizing graph. Testing the minimum against a straight-line competitor
suffices, since the reduced second derivative is computed on its tangent. -/
theorem certificate_minimizing_velocity {u : ℝ × Vec → ℝ} (hu : ContDiff ℝ ∞ u)
    {φ : ℝ → Vec} (hφ : ContDiffAt ℝ 4 φ 0) (h₀ : φ 0 = 0)
    (hs : ∀ᶠ t in 𝓝 0, fderiv ℝ (fun z => u (t,z)) (φ t) = 0)
    {c s z : ℝ} (ha : GenericAngle c s z) (p : PlaneVariation)
    (hp : Stationary (background c z) p)
    (hmin : ∀ᶠ t in 𝓝 0, u (t,φ t) ≤ u (t,t • p.displacement))
    (hobj : ∀ w : Vec, 4 * (iteratedDeriv 2 (fun t => u (t,t • w)) 0 / 2) = objective (background c z) p w) :
    deriv φ 0 = p.displacement ∧
      4 * (iteratedDeriv 2 (fun t => u (t,φ t)) 0 / 2) = second p := by
  have hjet := reduced_jets_on_line_at hu hφ hs 2 (by decide)
  rw [h₀] at hjet
  simp only [zero_add] at hjet
  have H := stationary_minimum ha hp
  let f := fun t : ℝ => u (t,t • p.displacement)
  let g := fun t : ℝ => u (t,φ t)
  have hf : ContDiffAt ℝ 2 f 0 := (hu.of_le (by decide)).contDiffAt.comp 0
    (contDiffAt_id.prodMk (contDiffAt_id.smul contDiffAt_const))
  have hg : ContDiffAt ℝ 2 g 0 := (hu.of_le (by decide)).contDiffAt.comp 0
    (contDiffAt_id.prodMk (hφ.of_le (by decide)))
  have hlocal : IsLocalMin (f-g) 0 := by
    filter_upwards [hmin] with t ht
    change u (0,((0:ℝ) • p.displacement)) - u (0,φ 0) ≤ _ - _
    rw [zero_smul,h₀,sub_self]
    exact sub_nonneg.mpr ht
  have hcmp := local_min_deriv₂ hlocal ((hf.sub hg).continuousAt)
  have hid : iteratedDeriv 2 (f-g) 0 = deriv (deriv (f-g)) 0 := by simp [iteratedDeriv_succ]
  rw [← hid,iteratedDeriv_sub hf hg] at hcmp
  have hv : deriv φ 0 = p.displacement := by
    by_contra hn
    have hstrict := H.2 _ hn
    have h₁ := hobj p.displacement
    have h₂ := hobj (deriv φ 0)
    rw [H.1] at h₁
    rw [hjet] at h₂
    change 0 ≤ iteratedDeriv 2 (fun t => u (t,t • p.displacement)) 0 -
      iteratedDeriv 2 (fun t => u (t,φ t)) 0 at hcmp
    linarith only [hstrict,hcmp,h₁,h₂]
  refine ⟨hv,?_⟩
  rw [← hjet,hv,hobj,H.1]

end Petersen.Certificate.BackgroundJets
