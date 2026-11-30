import Petersen.TorusCubicParameter
import Petersen.FinalCurvatureCriterion

/-! # Uniform coercivity of the physical quadratic for small amplitudes -/

noncomputable section
open Filter Topology Metric
open scoped ContDiff Matrix
namespace Petersen.CompactPlanes
open Background Background.LatitudeSlice Perturbation MetricFamily AngularVariation
open DiagonalAxes Certificate.BackgroundJets

/-- Uniform over the northern flag hemisphere at one fixed amplitude. -/
def NorthQuadraticBound {t : ℝ} (ht : 0<t) (v : AmplitudeSpace) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) :=
  ∃ C : ℝ, ∀ (F : LatitudeSlice.Axes), 0≤F.b ⬝ᵥ north → ∀ (c s : ℝ) (h : c^2+s^2=1),
    |flagJet ht v hf F.rotation h 2| ≤ C*((F.b 0)^2+(F.b 1)^2)

private def sample : Fin 6 → Angle := ![(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1)]
private def weights (x : Angle) : Fin 6 → ℝ :=
  let c:=x.1; let d:=x.2
  ![-c^2-d^2+c*d,(c+c^2)/2-c*d,(-c+c^2)/2,(d+d^2)/2-c*d,(-d+d^2)/2,c*d]

private theorem weights_continuous (i : Fin 6) : Continuous (fun x=>weights x i) := by
  fin_cases i <;> dsimp [weights] <;> fun_prop

private theorem weights_zero (i : Fin 6) : weights 0 i=0 := by fin_cases i <;> norm_num [weights]

private theorem flag_interpolation {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) (F : LatitudeSlice.Axes) {a b : ℝ} (h : a^2+b^2=1) (c d : ℝ) :
    let Q (x y : ℝ) := flagJet ht (cubicDirections 1 1 x y) hf F.rotation h 2
    Q c d - Q 0 0=∑ i, weights (c,d) i*Q (sample i).1 (sample i).2 := by
  dsimp only
  obtain ⟨H,hH⟩ := flagJet_multilinear ht hf hχ F.rotation h 2
  let T := (MultilinearMap.ofSubsingleton ℝ AmplitudeSpace _ (0 : Fin 1)).symm H.toMultilinearMap.curryRight
  have hT (v : AmplitudeSpace) : flagJet ht v hf F.rotation h 2=T v v := by
    rw [hH]
    change H (fun _=>v)=H (Fin.snoc (fun _ : Fin 1 => v) v)
    congr 1
    ext i; fin_cases i <;> rfl
  let u:=cubicDirections 1 1 0 0
  let v:=cubicDirections 0 0 1 0
  let w:=cubicDirections 0 0 0 1
  have he (x y : ℝ) : cubicDirections 1 1 x y=u+x • v+y • w := by
    ext i; fin_cases i <;> simp [cubicDirections,u,v,w,Matrix.cons_val_two,Matrix.cons_val_three]
  simp only [hT,he,Fin.sum_univ_succ]
  simp [weights,sample,map_add,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

/-- The precise six interpolation coefficients tend to zero with c,d. Thus
bounds on the individual amplitude rays suffice for a common coercivity radius. -/
theorem small_quadratic_coercivity {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues}
    (hf : SmoothCorrections f) (hχ : ∀ p,(f p).chi=0) {m : ℝ} (hm : 0<m)
    (hbase : ∀ (F : LatitudeSlice.Axes), 0≤F.b ⬝ᵥ north → ∀ (a b : ℝ) (h : a^2+b^2=1),
      m*((F.b 0)^2+(F.b 1)^2)≤flagJet ht (cubicDirections 1 1 0 0) hf F.rotation h 2)
    (hb : ∀ c d, NorthQuadraticBound ht (cubicDirections 1 1 c d) hf) :
    ∃ ε : ℝ, 0<ε ∧ ∀ c d : ℝ, |c|<ε → |d|<ε → ∀ (F : LatitudeSlice.Axes), 0≤F.b ⬝ᵥ north →
      ∀ (a b : ℝ) (h : a^2+b^2=1), (m/2)*((F.b 0)^2+(F.b 1)^2)≤flagJet ht (cubicDirections 1 1 c d) hf F.rotation h 2 := by
  choose C hC using fun i : Fin 6 => hb (sample i).1 (sample i).2
  let E (x : Angle) := ∑ i, |weights x i| *C i
  have he : Continuous E := continuous_finsetSum _ (fun i _=>(weights_continuous i).abs.mul continuous_const)
  have hzero : E 0=0 := by simp [E,weights_zero]
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (he.continuousAt.eventually_lt (g:=fun _=>m/2) continuousAt_const (by rw [hzero]; positivity))
  refine ⟨ε,hε,?_⟩
  intro c d hc hd F hn a b h
  let ρ := (F.b 0)^2+(F.b 1)^2
  let Q (x y : ℝ) := flagJet ht (cubicDirections 1 1 x y) hf F.rotation h 2
  have hρ : 0≤ρ := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmem : (c,d)∈Metric.ball (0:Angle) ε := by
    simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] using And.intro hc hd
  have hE : E (c,d) < m/2 := hh hmem
  have hQ : |Q c d - Q 0 0|≤(m/2)*ρ := calc
    _ = |∑ i, weights (c,d) i*Q (sample i).1 (sample i).2| := congrArg abs (flag_interpolation ht hf hχ F h c d)
    _ ≤ ∑ i, |weights (c,d) i*Q (sample i).1 (sample i).2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |weights (c,d) i| *(C i*ρ) := by
      apply Finset.sum_le_sum; intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC i F hn a b h) (abs_nonneg _)
    _ = E (c,d)*ρ := by simp only [E,Finset.sum_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hE.le hρ
  have hlow : m*ρ ≤ Q 0 0 := hbase F hn a b h
  change _≤Q c d
  change m/2*ρ≤_
  linarith only [(abs_le.mp hQ).1,hlow]

/-- Section 5 gives the positive central lower bound in the raw, sectional
second-derivative normalization used for the final hemisphere criterion. -/
theorem diagonal_north_coercive {t : ℝ} (ht : 0<t) {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f)
    {ma mb : ℝ} (ha : 0<ma) (hb : 0<mb) (hlaw : DiagonalLaw ht f ma mb) :
    ∃ m : ℝ, 0<m ∧ ∀ (F : LatitudeSlice.Axes), 0≤F.b ⬝ᵥ north → ∀ (a b : ℝ) (h : a^2+b^2=1),
      m*((F.b 0)^2+(F.b 1)^2)≤flagJet ht (cubicDirections 1 1 0 0) hf F.rotation h 2 := by
  let v:=cubicDirections 1 1 0 0
  obtain ⟨g,_,_,he,hbg,hg⟩ := smooth_deformation ht (amplitudes v) hf
  have hS : 0<2*(1+2*t) := by positivity
  refine ⟨2*(1+2*t)*min ma mb,mul_pos hS (lt_min ha hb),?_⟩
  intro F hn a b h
  let M:=sectionalMinimum ht hg hbg F.rotation h
  have he₂ := (hlaw.moving hf 1 1 hg he F h M).self_of_nhds (show centralFlag a b∈validFlags from ⟨originAxes,rfl,rfl,h⟩)
  rw [flagJet_eq ht v hf F.rotation h he M 2,he₂]
  change _≤2*(1+2*t)*((1*(ex ⬝ᵥ F.linear ez))^2*ma+(1*(ey ⬝ᵥ F.linear ez))^2*mb)
  rw [F.linear_b,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hS.le
  simpa using diagonal_coercivity ma mb 1 1 F.b

end Petersen.CompactPlanes
