import Petersen.CertificateMetricRay

/-! # The Cheeger metric and its spatial two-jet for arbitrary positive time

Writing a = 1 + 1/t makes the two nonconstant eigenvalue denominators
a + c and a - c, with c the inner product of the two sphere points. -/

noncomputable section
namespace Petersen.BackgroundTime
open Certificate Certificate.BackgroundJets Certificate.Jet₂ Matrix Background
open scoped Matrix ContDiff

def time (a : ℝ) := (a-1)⁻¹

theorem time_pos {a : ℝ} (ha : 1<a) : 0 < time a := inv_pos.mpr (sub_pos.mpr ha)

theorem denom_pos {a c : ℝ} (ha : 1 < a) (hc : c*c ≤ 1) : 0 < a*a-c*c := by
  nlinarith only [ha,hc,mul_pos (sub_pos.mpr ha) (show 0<a+1 by linarith)]

private theorem axis_formula (p : Background.Total) (a : ℝ) (hp : p.1 ⬝ᵥ p.1=1)
    (hq : p.2 ⬝ᵥ p.2=1) (v : Background.Vec) :
    Background.axisOperator p (time a) v = (a+1) • v - (p.1 ⬝ᵥ v) • p.1 - (p.2 ⬝ᵥ v) • p.2 := by
  change (a-1)⁻¹⁻¹ • v + (p.1 ⨯₃ (v ⨯₃ p.1) + p.2 ⨯₃ (v ⨯₃ p.2)) = _
  rw [inv_inv,cross_cross_eq_smul_sub_smul',cross_cross_eq_smul_sub_smul',hp,hq,
    dotProduct_comm v p.1,dotProduct_comm v p.2]
  ext i; simp; ring

theorem axis_inverse {a : ℝ} (ha : 1<a) (p : Background.Total) (hp : p.1 ⬝ᵥ p.1=1)
    (hq : p.2 ⬝ᵥ p.2=1) (v w : Background.Vec) :
    w ⬝ᵥ (axisEquiv p (time_pos ha)).symm v =
      (w ⬝ᵥ v + (a*((p.1 ⬝ᵥ w)*(p.1 ⬝ᵥ v) + (p.2 ⬝ᵥ w)*(p.2 ⬝ᵥ v)) +
        (p.1 ⬝ᵥ p.2)*((p.1 ⬝ᵥ w)*(p.2 ⬝ᵥ v) + (p.2 ⬝ᵥ w)*(p.1 ⬝ᵥ v)))/
        (a*a-(p.1 ⬝ᵥ p.2)*(p.1 ⬝ᵥ p.2)))/(a+1) := by
  let k := p.1 ⬝ᵥ p.2
  have hk : 0<a*a-k*k := by
    apply denom_pos ha
    have h : 0 ≤ (p.1 ⨯₃ p.2) ⬝ᵥ (p.1 ⨯₃ p.2) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [cross_dot_cross,hp,hq,dotProduct_comm p.2 p.1] at h
    dsimp [k]; linarith
  have hp₁ : a+1 ≠ 0 := by linarith
  obtain ⟨x,rfl⟩ := (axisEquiv p (time_pos ha)).surjective v
  rw [LinearEquiv.symm_apply_apply]
  have hx : axisEquiv p (time_pos ha) x = _ := axis_formula p a hp hq x
  rw [hx]
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul,hp,hq,mul_one]
  rw [dotProduct_comm p.2 p.1,dotProduct_comm w p.1,dotProduct_comm w p.2]
  change _ = (_ + (_+_)/(a*a-k*k))/(a+1)
  generalize hD : a*a-k*k = D at hk ⊢
  field_simp [hk.ne',hp₁]
  rw [← hD]
  dsimp [k]
  ring

theorem metric_formula {a : ℝ} (ha : 1<a) (p : Background.Total) (hp : p.1 ⬝ᵥ p.1=1)
    (hq : p.2 ⬝ᵥ p.2=1) (x y : Background.Total) :
    Background.metric p (time_pos ha) x y =
      (Background.round x y - (Background.momentum p y ⬝ᵥ Background.momentum p x +
        axisCorrection a (p.1 ⬝ᵥ p.2) p.1 p.2 (Background.momentum p y) (Background.momentum p x)/
          (a*a-(p.1 ⬝ᵥ p.2)*(p.1 ⬝ᵥ p.2)))/(a+1))/2 := by
  rw [Background.metric_woodbury,axis_inverse ha _ hp hq]
  simp only [axisCorrection,dot3,Matrix.vec3_dotProduct]

def metricJet (m c s : ℝ) (d : Certificate.Vec) (i j : Fin 4) : Jet₂ :=
  let a := sphere 1 0 (d 0) (d 1)
  let b := sphere c s (d 2) (d 3)
  let col : Fin 4 → Triple Jet₂ := ![a.dU,a.dV,b.dU,b.dV]
  let p : Fin 4 → Triple Jet₂ := ![a.p,a.p,b.p,b.p]
  let v := cross3 (p i) (col i)
  let w := cross3 (p j) (col j)
  let k := dot3 a.p b.p
  let G := if i.val / 2 = j.val / 2 then dot3 (col i) (col j) else scalar 0
  let corr := axisCorrection (scalar m) k a.p b.p v w
  (G - (dot3 v w + corr*reciprocal (scalar (m*m)-k*k))*scalar (1/(m+1))) * scalar (1/2)

def realMetricRay (m c s : ℝ) (d : Certificate.Vec) (i j : Fin 4) (t : ℝ) :=
  let a := sample 1 0 (d 0) (d 1) t
  let b := sample c s (d 2) (d 3) t
  let col : Fin 4 → Triple ℝ := ![a.dU,a.dV,b.dU,b.dV]
  let p : Fin 4 → Triple ℝ := ![a.p,a.p,b.p,b.p]
  let v := cross3 (p i) (col i)
  let w := cross3 (p j) (col j)
  let k := dot3 a.p b.p
  let G := if i.val / 2 = j.val / 2 then dot3 (col i) (col j) else 0
  let corr := axisCorrection m k a.p b.p v w
  (G - (dot3 v w + corr*(m*m-k*k)⁻¹)*(1/(m+1)))*(1/2)

theorem metricJet_correct {m c s : ℝ} (h : m*m-c*c ≠ 0) (d : Certificate.Vec) (i j : Fin 4) :
    HasJet (realMetricRay m c s d i j) (metricJet m c s d i j) := by
  let a := sphere 1 0 (d 0) (d 1)
  let b := sphere c s (d 2) (d 3)
  let ar := sample 1 0 (d 0) (d 1)
  let br := sample c s (d 2) (d 3)
  let col : Fin 4 → Triple Jet₂ := ![a.dU,a.dV,b.dU,b.dV]
  let colr : ℝ → Fin 4 → Triple ℝ := fun t => ![(ar t).dU,(ar t).dV,(br t).dU,(br t).dV]
  let p : Fin 4 → Triple Jet₂ := ![a.p,a.p,b.p,b.p]
  let pr : ℝ → Fin 4 → Triple ℝ := fun t => ![(ar t).p,(ar t).p,(br t).p,(br t).p]
  have hpa (n) : HasJet (fun t => (ar t).p n) (a.p n) := (sample_jets _ _ _ _ _).1
  have hpb (n) : HasJet (fun t => (br t).p n) (b.p n) := (sample_jets _ _ _ _ _).1
  have hcol (r : Fin 4) (n) : HasJet (fun t => colr t r n) (col r n) := by
    fin_cases r
    · exact (sample_jets _ _ _ _ _).2.1
    · exact (sample_jets _ _ _ _ _).2.2
    · exact (sample_jets _ _ _ _ _).2.1
    · exact (sample_jets _ _ _ _ _).2.2
  have hpoint (r : Fin 4) (n) : HasJet (fun t => pr t r n) (p r n) := by
    fin_cases r
    · exact hpa _
    · exact hpa _
    · exact hpb _
    · exact hpb _
  have hx (r : Fin 4) (n) : HasJet (fun t => cross3 (pr t r) (colr t r) n)
      (cross3 (p r) (col r) n) := HasJet.cross (hpoint r) (hcol r) n
  let k := dot3 a.p b.p
  let kr := fun t => dot3 (ar t).p (br t).p
  have hk : HasJet kr k := HasJet.dot hpa hpb
  let V r := cross3 (p r) (col r)
  let Vr t r := cross3 (pr t r) (colr t r)
  have haxis : HasJet (fun t => axisCorrection m (kr t) (ar t).p (br t).p (Vr t i) (Vr t j))
      (axisCorrection (scalar m) k a.p b.p (V i) (V j)) := by
    exact ((HasJet.const m).mul (((HasJet.dot hpa (hx i)).mul (HasJet.dot hpa (hx j))).add
      ((HasJet.dot hpb (hx i)).mul (HasJet.dot hpb (hx j))))).add
      (hk.mul (((HasJet.dot hpa (hx i)).mul (HasJet.dot hpb (hx j))).add
        ((HasJet.dot hpb (hx i)).mul (HasJet.dot hpa (hx j)))))
  have hnorm : (scalar (m*m)-k*k).value ≠ 0 := by
    change ((scalar (m*m)).sub (k.mul k)).value ≠ 0
    simpa [k, a, b, dot3, sphere, BackgroundJets.scalar, Jet₂.sub, Jet₂.mul,
      (show ∀ x y : Jet₂, x+y=x.add y from fun _ _ => rfl),
      (show ∀ x y : Jet₂, x*y=x.mul y from fun _ _ => rfl), Jet₂.add] using h
  have hG : HasJet (fun t => if i.val/2 = j.val/2 then dot3 (colr t i) (colr t j) else 0)
      (if i.val/2 = j.val/2 then dot3 (col i) (col j) else scalar 0) := by
    split_ifs
    · exact HasJet.dot (hcol i) (hcol j)
    · exact HasJet.const 0
  exact (hG.sub (((HasJet.dot (hx i) (hx j)).add
    (haxis.mul (((HasJet.const (m*m)).sub (hk.mul hk)).inv hnorm))).mul
      (HasJet.const (1/(m+1))))).mul (HasJet.const (1/2))


private theorem dot3_real (a b : Triple ℝ) : dot3 a b = a ⬝ᵥ b := by simp [dot3,Matrix.vec3_dotProduct]
private theorem cross3_real (a b : Triple ℝ) : cross3 a b = a ⨯₃ b := rfl

theorem realMetricRay_eq_metric {m c s : ℝ} (hm₀ : 1<m) (hc : c^2+s^2=1) (d : Certificate.Vec) (i j : Fin 4) (t : ℝ) :
    let a := sample 1 0 (d 0) (d 1) t
    let b := sample c s (d 2) (d 3) t
    let v := coordinateColumns a b
    realMetricRay m c s d i j t =
      Background.metric (a.p,b.p) (time_pos hm₀) (v i) (v j) := by
  dsimp only
  let a := sample 1 0 (d 0) (d 1) t
  let b := sample c s (d 2) (d 3) t
  let p : Background.Total := (a.p,b.p)
  let col : Fin 4 → Triple ℝ := ![a.dU,a.dV,b.dU,b.dV]
  let point : Fin 4 → Triple ℝ := ![a.p,a.p,b.p,b.p]
  have hm r : Background.momentum p (coordinateColumns a b r) = cross3 (point r) (col r) := by
    fin_cases r <;> simp [Background.momentum, coordinateColumns, col, point, cross3_real, p]
  have hg : Background.round (coordinateColumns a b i) (coordinateColumns a b j) =
      if i.val/2=j.val/2 then dot3 (col i) (col j) else 0 := by
    fin_cases i <;> fin_cases j <;> simp [Background.round, coordinateColumns, col, dot3_real]
  change _ = Background.metric p _ (coordinateColumns a b i) (coordinateColumns a b j)
  rw [metric_formula hm₀ p (sample_unit _ _ _ _ _ (by norm_num)) (sample_unit _ _ _ _ _ hc),
    hm, hm, hg]
  unfold realMetricRay
  dsimp only [p]
  simp only [← dot3_real, div_eq_mul_inv]
  change (_ - (dot3 (cross3 (point i) (col i)) (cross3 (point j) (col j)) + _)*_) * _ = _
  simp only [axisCorrection]
  rw [show dot3 (cross3 (point j) (col j)) (cross3 (point i) (col i)) =
    dot3 (cross3 (point i) (col i)) (cross3 (point j) (col j)) by
      simp [dot3_real, dotProduct_comm]]
  dsimp only [a, b, col, point]
  ring

/-- These jets are the first and second Taylor coefficients of the Cheeger
metric in the normalized coordinate chart, along an arbitrary spatial ray. -/
theorem metricJet_derivatives {m c s : ℝ} (hm₀ : 1<m) (hc : c^2+s^2=1) (d : Certificate.Vec) (i j : Fin 4) :
    let F := fun t =>
      let a := sample 1 0 (d 0) (d 1) t
      let b := sample c s (d 2) (d 3) t
      let w := coordinateColumns a b
      Background.metric (a.p,b.p) (time_pos hm₀) (w i) (w j)
    (metricJet m c s d i j).linear = deriv F 0 ∧
      (metricJet m c s d i j).quadratic = iteratedDeriv 2 F 0 / 2 := by
  have hk : m*m-c*c ≠ 0 := (denom_pos hm₀ (by nlinarith [sq_nonneg s])).ne'
  obtain ⟨f,hf,hjet⟩ := metricJet_correct hk d i j
  have he := funext (realMetricRay_eq_metric hm₀ hc d i j)
  rw [← hjet]
  simp [Jet₂.ofSmooth, hf, he, iteratedDeriv_one]

end Petersen.BackgroundTime
