import Petersen.GaugeComparisonJets

/-! # Comparing actual curvature coefficients on a fixed tangent plane -/

noncomputable section
open scoped ContDiff Matrix
open Matrix Filter Topology
namespace Petersen.GaugeComparison
open FlatCoordinates LocalComparison Certificate

/-- Differences of the metric derivatives, before factorial normalization. -/
def firstDifference (G H : Family) := timeD G - timeD H
def secondDifference (G H : Family) := timeD (timeD G) - timeD (timeD H)

theorem timeD_smooth {G : Family} (hg : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (timeD G) := d_smooth hg _

theorem Expression.eval_sub (e : Expression) {G H : Family} (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H) :
    e.eval (G-H) = e.eval G - e.eval H := by
  induction e with
  | entry a b => rfl
  | space a e ih =>
    funext q
    simp only [Expression.eval,ih,d,fderiv_sub ((e.smooth hg).differentiable (by simp) q)
      ((e.smooth hh).differentiable (by simp) q),ContinuousLinearMap.sub_apply,Pi.sub_apply]
  | add e f ih jh => funext q; simp only [eval,ih,jh,Pi.sub_apply]; ring
  | scale r e ih => funext q; simp only [eval,ih,Pi.sub_apply]; ring

theorem Expression.spatial_sub (e : Expression) {G H : Family} (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H)
    (s : ℝ) (x : E₄) :
    e.spatial (slice (G-H) s) x = e.spatial (slice G s) x - e.spatial (slice H s) x := by
  rw [e.eval_slice (G := G-H) (hg.sub hh), e.eval_slice hg, e.eval_slice hh, e.eval_sub hg hh]; rfl

theorem gamma_sub {G H : Family} (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H)
    (s : ℝ) (x a b c : E₄) :
    christoffel (slice (G-H) s) x a b c = christoffel (slice G s) x a b c - christoffel (slice H s) x a b c := by
  simpa only [Expression.gamma_eval] using (Expression.gamma a b c).spatial_sub hg hh s x

theorem gamma_deriv {G : Family} (hg : ContDiff ℝ ∞ G) (s : ℝ) (x a b c : E₄) :
    HasDerivAt (fun t => christoffel (slice G t) x a b c) (christoffel (slice (timeD G) s) x a b c) s := by
  simpa only [Expression.gamma_eval] using (Expression.gamma a b c).parameter_deriv hg s x

theorem principal_deriv {G : Family} (hg : ContDiff ℝ ∞ G) (s : ℝ) (x a b : E₄) :
    HasDerivAt (fun t => principalCurvature (slice G t) x a b) (principalCurvature (slice (timeD G) s) x a b) s := by
  simpa only [Expression.principal_eval] using (Expression.principal a b).parameter_deriv hg s x

theorem det_smooth {A : ℝ → Matrix FrameIndex FrameIndex ℝ}
    (h : ∀ i j, ContDiff ℝ ∞ (fun s => A s i j)) : ContDiff ℝ ∞ (fun s => (A s).det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => h (σ i) i)

theorem inverse_smooth_at {G : Family} (hg : ContDiff ℝ ∞ G) (s₀ : ℝ) (x : E₄)
    (hn : (metricMatrix (slice G s₀) x).det ≠ 0) (i j : FrameIndex) :
    ContDiffAt ℝ ∞ (fun s => (metricMatrix (slice G s) x)⁻¹ i j) s₀ := by
  let A := fun s => metricMatrix (slice G s) x
  have ha (k l : FrameIndex) : ContDiff ℝ ∞ (fun s => A s k l) :=
    ((hg.comp (contDiff_id.prodMk (contDiff_const (c := x)))).clm_apply contDiff_const).clm_apply contDiff_const
  have hadj : ContDiff ℝ ∞ (fun s => (A s).adjugate i j) := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro k l
    by_cases h : k = j
    · subst k; simpa only [Matrix.updateRow_self] using (contDiff_const (c := (Pi.single (M := fun _ : FrameIndex => ℝ) i 1) l))
    · simpa only [Matrix.updateRow_ne h] using ha k l
  change ContDiffAt ℝ ∞ (fun s => (A s)⁻¹ i j) s₀
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
  exact ((det_smooth ha).contDiffAt.inv hn).mul hadj.contDiffAt

theorem inverse_smooth {G : Family} (hg : ContDiff ℝ ∞ G) (x : E₄)
    (hn : (metricMatrix (slice G 0) x).det ≠ 0) (i j : FrameIndex) :
    ContDiffAt ℝ ∞ (fun s => (metricMatrix (slice G s) x)⁻¹ i j) 0 :=
  inverse_smooth_at hg 0 x hn i j

theorem smooth_inputs {G : Family} (hg : ContDiff ℝ ∞ G) (x X Y : E₄)
    (hn : (metricMatrix (slice G 0) x).det ≠ 0) : SmoothCurvatureInputs (slice G) x X Y := by
  have h (e : Expression) : ContDiffAt ℝ ∞ (fun s => e.spatial (slice G s) x) 0 := by
    simp only [e.eval_slice hg]
    exact ((e.smooth hg).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  refine ⟨?_,inverse_smooth hg x hn,?_,?_,?_⟩
  · simpa only [Expression.principal_eval] using h (.principal X Y)
  all_goals intro i; simpa only [Expression.gamma_eval] using h (.gamma _ _ (coordBasis i))

/-- Along a parallel torus frame the normalized second variation difference
equals the linear principal curvature operator applied to the difference
of the two second metric coefficients. -/
theorem fixed_quadratic {G H : Family} (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H)
    {T : Submodule ℝ E₄} {Ω : Set E₄} (hΩ : IsOpen Ω)
    (hj : VanishingJets T Ω (slice (firstDifference G H) 0))
    (hbg : slice G 0 = slice H 0) {x X Y : E₄} (hx : x ∈ Ω) (ht : x ∈ T) (hX : X ∈ T) (hY : Y ∈ T)
    (hn : (metricMatrix (slice G 0) x).det ≠ 0)
    (hpar : ∀ a ∈ T, ∀ b ∈ T, ∀ c, christoffel (slice G 0) x a b c = 0) :
    (iteratedDeriv 2 (fun s => coordinateCurvature (slice G s) x X Y) 0 -
      iteratedDeriv 2 (fun s => coordinateCurvature (slice H s) x X Y) 0)/2 =
      principalCurvature (slice (secondDifference G H) 0) x X Y / 2 := by
  let g := smooth_inputs hg x X Y hn
  let h := smooth_inputs hh x X Y (hbg ▸ hn)
  let D := (smoothData g).map taylor
  let E := (smoothData h).map taylor
  have h₀ : ∀ i, PowerSeries.coeff 0 (D.xy i) = 0 ∧ PowerSeries.coeff 0 (D.xx i) = 0 ∧
      PowerSeries.coeff 0 (D.yy i) = 0 := fun i => by
    simp [D,CurvatureData.map,smoothData,hpar X hX Y hY,hpar X hX X hX,hpar Y hY Y hY]
  have h₀' : ∀ i, PowerSeries.coeff 0 (E.xy i) = 0 ∧ PowerSeries.coeff 0 (E.xx i) = 0 ∧
      PowerSeries.coeff 0 (E.yy i) = 0 := fun i => by
    simp [E,CurvatureData.map,smoothData,←hbg,hpar X hX Y hY,hpar X hX X hX,hpar Y hY Y hY]
  have hi (i j) : PowerSeries.coeff 0 (D.inv i j) = PowerSeries.coeff 0 (E.inv i j) := by
    simp [D,E,CurvatureData.map,smoothData,hbg]
  have hc (a b : E₄) (ha : a ∈ T) (hb : b ∈ T) (c : E₄) :
      christoffel (slice (timeD G) 0) x a b c = christoffel (slice (timeD H) 0) x a b c := by
    apply sub_eq_zero.mp
    rw [← gamma_sub (timeD_smooth hg) (timeD_smooth hh)]
    exact hj.christoffel_zero (slice_smooth ((timeD_smooth hg).sub (timeD_smooth hh)) _) hΩ hx ht ha hb c
  have ht₁ (a b : E₄) (ha : a ∈ T) (hb : b ∈ T) (c : E₄) :
      deriv (fun s => christoffel (slice G s) x a b c) 0 = deriv (fun s => christoffel (slice H s) x a b c) 0 := by
    rw [(gamma_deriv hg ..).deriv,(gamma_deriv hh ..).deriv]; exact hc a b ha hb c
  have H₀ := compare_quadratic D E h₀ h₀' hi
    (fun i => by simpa [D,E,CurvatureData.map,smoothData] using ht₁ X Y hX hY (coordBasis i))
    (fun i => by simpa [D,E,CurvatureData.map,smoothData] using ht₁ X X hX hX (coordBasis i))
    (fun i => by simpa [D,E,CurvatureData.map,smoothData] using ht₁ Y Y hY hY (coordBasis i))
  have hsecond {F : Family} (hf : ContDiff ℝ ∞ F) :
      iteratedDeriv 2 (fun s => principalCurvature (slice F s) x X Y) 0 =
        principalCurvature (slice (timeD (timeD F)) 0) x X Y := by
    simpa only [Expression.principal_eval] using (Expression.principal X Y).parameter_second hf 0 x
  rw [sub_div,show (2:ℝ) = (2:ℕ).factorial by norm_num [Nat.factorial],coordinateCurvature_coeff g,coordinateCurvature_coeff h]
  rw [H₀]
  simp only [D,E,CurvatureData.map,smoothData,taylor_coeff,hsecond hg,hsecond hh]
  have he := (Expression.principal X Y).spatial_sub (timeD_smooth (timeD_smooth hg))
    (timeD_smooth (timeD_smooth hh)) 0 x
  simp only [Expression.principal_eval] at he
  rw [secondDifference,he]
  norm_num [Nat.factorial]
  ring

end Petersen.GaugeComparison
