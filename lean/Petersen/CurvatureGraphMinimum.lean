import Petersen.AxisGraphBackground
import Petersen.GraphConvolution

/-! # Stationary reduction for coordinate curvature graph families -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Filter Topology Metric CheegerCurvature
open scoped ContDiff

def curvatureGraph (F : ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (q : ℝ) (v : Vec) :=
  let x : Vec := ![1,v 0,0,v 1]
  let y : Vec := ![0,v 2,1,v 3]
  ∑ i : Fin 6, ∑ j : Fin 6, area x y (pairs i).1 (pairs i).2 * area x y (pairs j).1 (pairs j).2 *
    F q (pairs i).1 (pairs i).2 (pairs j).1 (pairs j).2

theorem curvatureGraph_extension {F : ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hF : ∀ i j k l, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f =ᶠ[𝓝 0] fun q=>F q i j k l) :
    ∃ u : ℝ × Vec → ℝ, ContDiff ℝ ∞ u ∧ ∀ᶠ q in 𝓝 (0:ℝ), ∀ v, u (q,v) = curvatureGraph F q v := by
  choose f hf he using hF
  let X (v : Vec) : Vec := ![1,v 0,0,v 1]
  let Y (v : Vec) : Vec := ![0,v 2,1,v 3]
  let W (i : Fin 6) (v : Vec) := area (X v) (Y v) (pairs i).1 (pairs i).2
  let u (a : ℝ × Vec) : ℝ := ∑ i, ∑ j, W i a.2 * W j a.2 * f (pairs i).1 (pairs i).2 (pairs j).1 (pairs j).2 a.1
  refine ⟨u,?_,?_⟩
  · have hX (i : Fin 4) : ContDiff ℝ ∞ (fun v => X v i) := by fin_cases i <;> simp [X] <;> fun_prop
    have hY (i : Fin 4) : ContDiff ℝ ∞ (fun v => Y v i) := by fin_cases i <;> simp [Y] <;> fun_prop
    have hW (i) : ContDiff ℝ ∞ (W i) :=
      ((hX _).mul (hY _)).sub ((hX _).mul (hY _))
    apply ContDiff.sum; intro i _
    apply ContDiff.sum; intro j _
    exact (((hW i).comp contDiff_snd).mul ((hW j).comp contDiff_snd)).mul
      ((hf _ _ _ _).comp contDiff_fst)
  · have hall : ∀ᶠ q in 𝓝 (0:ℝ), ∀ i j k l, f i j k l q = F q i j k l := by
      simpa only [Filter.eventually_all] using he
    filter_upwards [hall] with q hq v
    simp only [u,hq,W,X,Y,curvatureGraph]

theorem curvatureGraph_minimum {c s z : ℝ} (h : GenericAngle c s z) (g : ℝ → Vec → ℝ) (p : PlaneVariation)
    (hext : ∃ u : ℝ × Vec → ℝ, ContDiff ℝ ∞ u ∧ ∀ᶠ q in 𝓝 (0:ℝ), ∀ v, u (q,v) = g q v)
    (hbase : g 0 0=0) (hg : ∀ v,graphLower c s v ≤ g 0 v)
    (hp : Stationary (background c z) p)
    (hobj : ∀ w, 4 * (iteratedDeriv 2 (fun q => g q (q • w)) 0 / 2) = objective (background c z) p w) :
    ∃ (φ : ℝ → Vec) (r : ℝ), 0 < r ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
      (∀ᶠ q in 𝓝 0, φ q ∈ ball 0 r ∧ IsMinOn (g q) (closedBall 0 r) (φ q)) ∧
      deriv φ 0 = p.displacement ∧ 4 * (iteratedDeriv 2 (fun q => g q (φ q)) 0 / 2) = second p ∧
      ∀ n:ℕ, n<4 → iteratedDeriv n (fun q=>g q (φ q)) 0=iteratedDeriv n (fun q=>g q (q • p.displacement)) 0 := by
  obtain ⟨u,hu,he⟩ := hext
  have hzero : u (0,0) = 0 := (he.self_of_nhds 0).trans hbase
  have hbound (v : Vec) : graphLower c s v ≤ u (0,v) := (hg v).trans_eq (he.self_of_nhds v).symm
  have hstrict : ∀ᶠ v in 𝓝 (0 : Vec), v ≠ 0 → u (0,0) < u (0,v) :=
    .of_forall fun v hv => by rw [hzero]; exact (graphLower_pos h hv).trans_le (hbound v)
  have hH := normalHessian_invertible_of_growth hu (0:ℝ) (fun v hv => by
    refine ⟨graphLower c s v,graphLower_pos h hv,.of_forall fun t => ?_⟩
    rw [hzero,sub_zero,mul_comm,← graphLower_smul]
    exact hbound _)
  obtain ⟨φ,r,hr,hφ,hsm,hm⟩ := smooth_normal_minimum hu 0 hstrict hH
  have hs : ∀ᶠ t in 𝓝 0, fderiv ℝ (fun v => u (t,v)) (φ t) = 0 :=
    hm.mono fun _ ht => (ht.2.isLocalMin (closedBall_mem_nhds_of_mem ht.1)).fderiv_eq_zero
  have htend : Tendsto (fun t : ℝ => t • p.displacement) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_smul] using (continuous_id.smul (continuous_const (y := p.displacement))).tendsto (0:ℝ)
  have hmin : ∀ᶠ t in 𝓝 0, u (t,φ t) ≤ u (t,t • p.displacement) := by
    filter_upwards [hm,htend (Metric.ball_mem_nhds _ hr)] with t ht htv
    exact ht.2 (ball_subset_closedBall htv)
  have hline (ψ : ℝ → Vec) : (fun t => u (t,ψ t)) =ᶠ[𝓝 0] fun t => g t (ψ t) :=
    he.mono fun t ht => ht _
  obtain ⟨hd,hsecond⟩ := certificate_minimizing_velocity hu (hsm.of_le (by decide)) hφ hs h p
    hp hmin (fun w => by rw [(hline _).iteratedDeriv_eq 2,hobj])
  refine ⟨φ,r,hr,hφ,hsm,?_,hd,?_,?_⟩
  · filter_upwards [hm,he] with t ht het
    rw [← funext het]
    exact ht
  · rw [← (hline φ).iteratedDeriv_eq 2,hsecond]
  · intro n hn
    have hj := reduced_jets_on_line_at hu (hsm.of_le (by decide)) hs n hn
    rw [hφ,hd] at hj
    simp only [zero_add] at hj
    rw [← (hline φ).iteratedDeriv_eq n,← hj,(hline _).iteratedDeriv_eq n]

end Petersen.Certificate.BackgroundJets
