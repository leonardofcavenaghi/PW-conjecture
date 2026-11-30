import Petersen.CertificateWoodbury

/-! # Relating spatial jet arithmetic to derivatives of real metric components -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Filter Topology
open scoped ContDiff

/-- The three Taylor coefficients of a function of the spatial ray parameter. -/
def HasJet (F : ℝ → ℝ) (j : Jet₂) : Prop := ∃ f : smoothAtZero, f.val = F ∧ ofSmooth f = j

namespace HasJet

theorem const (x : ℝ) : HasJet (fun _ => x) (scalar x) :=
  ⟨Jet₂.const x,rfl,ofSmooth_const x⟩

theorem add {f g a b} (hf : HasJet f a) (hg : HasJet g b) : HasJet (fun t => f t+g t) (a+b) := by
  obtain ⟨f,rfl,rfl⟩ := hf
  obtain ⟨g,rfl,rfl⟩ := hg
  exact ⟨f+g,rfl,ofSmooth_add _ _⟩

theorem sub {f g a b} (hf : HasJet f a) (hg : HasJet g b) : HasJet (fun t => f t-g t) (a-b) := by
  obtain ⟨f,rfl,rfl⟩ := hf
  obtain ⟨g,rfl,rfl⟩ := hg
  exact ⟨f-g,rfl,ofSmooth_sub _ _⟩

theorem mul {f g a b} (hf : HasJet f a) (hg : HasJet g b) : HasJet (fun t => f t*g t) (a*b) := by
  obtain ⟨f,rfl,rfl⟩ := hf
  obtain ⟨g,rfl,rfl⟩ := hg
  exact ⟨f*g,rfl,ofSmooth_mul _ _⟩

theorem inv {f a} (hf : HasJet f a) (hn : a.value ≠ 0) :
    HasJet (fun t => (f t)⁻¹) (reciprocal a) := by
  obtain ⟨f,rfl,rfl⟩ := hf
  have h0 : f.val 0 ≠ 0 := by simpa [ofSmooth] using hn
  let g : smoothAtZero := ⟨fun t => (f.val t)⁻¹,
    (show ContDiffAt ℝ ∞ f.val 0 from f.property).inv h0⟩
  refine ⟨g,rfl,?_⟩
  have he : (f*g).val =ᶠ[𝓝 0] (Jet₂.const 1).val := by
    filter_upwards [(show ContDiffAt ℝ ∞ f.val 0 from f.property).continuousAt.eventually_ne h0]
      with t ht using mul_inv_cancel₀ ht
  have hprod : ofSmooth (f*g) = ofSmooth (Jet₂.const 1) := by
    simp only [ofSmooth, taylor_congr he]
  rw [ofSmooth_mul, ofSmooth_const] at hprod
  have hr := mul_reciprocal (ofSmooth f) hn
  let a := ofSmooth f
  let b := ofSmooth g
  change b = _
  have hsame : a.mul b = a.mul (reciprocal a) := hprod.trans hr.symm
  rcases ha : a with ⟨a0,a1,a2⟩
  rcases hb : b with ⟨b0,b1,b2⟩
  have hnon : a0 ≠ 0 := by change a.value ≠ 0 at hn; simpa [ha] using hn
  rw [ha,hb] at hsame
  change Jet₂.mk b0 b1 b2 = reciprocal a
  rw [ha]
  simp only [Jet₂.mul, reciprocal, Jet₂.mk.injEq] at hsame ⊢
  obtain ⟨hval,hlin,hquad⟩ := hsame
  have hv := mul_left_cancel₀ hnon hval
  rw [hv] at hlin hquad
  have hl := mul_left_cancel₀ hnon (add_left_cancel hlin)
  rw [hl] at hquad
  exact ⟨hv,hl,mul_left_cancel₀ hnon (add_left_cancel hquad)⟩

theorem dot {v w : ℝ → Triple ℝ} {a b : Triple Jet₂}
    (hv : ∀ i, HasJet (fun t => v t i) (a i)) (hw : ∀ i, HasJet (fun t => w t i) (b i)) :
    HasJet (fun t => dot3 (v t) (w t)) (dot3 a b) :=
  (((hv 0).mul (hw 0)).add ((hv 1).mul (hw 1))).add ((hv 2).mul (hw 2))

theorem cross {v w : ℝ → Triple ℝ} {a b : Triple Jet₂}
    (hv : ∀ i, HasJet (fun t => v t i) (a i)) (hw : ∀ i, HasJet (fun t => w t i) (b i))
    (i : Fin 3) : HasJet (fun t => cross3 (v t) (w t) i) (cross3 a b i) := by
  fin_cases i
  · exact ((hv 1).mul (hw 2)).sub ((hv 2).mul (hw 1))
  · exact ((hv 2).mul (hw 0)).sub ((hv 0).mul (hw 2))
  · exact ((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))

end HasJet

/-- The smooth real chart point, and its two full coordinate derivative columns. -/
structure RealSphereSample where
  p : Triple ℝ
  dU : Triple ℝ
  dV : Triple ℝ

def sample (c s u v t : ℝ) : RealSphereSample :=
  let p : Triple ℝ := ![c,s,0]
  let a : Triple ℝ := ![-s,c,0]
  let b : Triple ℝ := ![0,0,1]
  ⟨fun i => chartComponent (p i) (a i) (b i) (t*u) (t*v),
   fun i => deriv (fun x => chartComponent (p i) (a i) (b i) x (t*v)) (t*u),
   fun i => deriv (fun y => chartComponent (p i) (b i) (a i) y (t*u)) (t*v)⟩

theorem sample_jets (c s u v : ℝ) (i : Fin 3) :
    HasJet (fun t => (sample c s u v t).p i) ((sphere c s u v).p i) ∧
    HasJet (fun t => (sample c s u v t).dU i) ((sphere c s u v).dU i) ∧
    HasJet (fun t => (sample c s u v t).dV i) ((sphere c s u v).dV i) := by
  refine ⟨⟨_,funext (chartRay_apply _ _ _ _ _),(sphere_position _ _ _ _ _).symm⟩,?_,?_⟩
  · exact ⟨_,funext (columnRay_apply _ _ _ _ _),(sphere_dU _ _ _ _ _).symm⟩
  · exact ⟨_,funext (columnRay_apply _ _ _ _ _),(sphere_dV _ _ _ _ _).symm⟩


/-- Real-valued metric coefficient before truncating the spatial parameter. -/
def realMetricRay (c s : ℝ) (d : Vec) (i j : Fin 4) (t : ℝ) :=
  let a := sample 1 0 (d 0) (d 1) t
  let b := sample c s (d 2) (d 3) t
  let col : Fin 4 → Triple ℝ := ![a.dU,a.dV,b.dU,b.dV]
  let p : Fin 4 → Triple ℝ := ![a.p,a.p,b.p,b.p]
  let v := cross3 (p i) (col i)
  let w := cross3 (p j) (col j)
  let k := dot3 a.p b.p
  let G := if i.val / 2 = j.val / 2 then dot3 (col i) (col j) else 0
  let corr := axisCorrection 2 k a.p b.p v w
  (G - (dot3 v w + corr*(4-k*k)⁻¹)*(1/3))*(1/2)

theorem metricJet_correct {c s : ℝ} (h : 4-c*c ≠ 0) (d : Vec) (i j : Fin 4) :
    HasJet (realMetricRay c s d i j) (metricJet c s d i j) := by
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
  have haxis : HasJet (fun t => axisCorrection 2 (kr t) (ar t).p (br t).p (Vr t i) (Vr t j))
      (axisCorrection (scalar 2) k a.p b.p (V i) (V j)) := by
    exact ((HasJet.const 2).mul (((HasJet.dot hpa (hx i)).mul (HasJet.dot hpa (hx j))).add
      ((HasJet.dot hpb (hx i)).mul (HasJet.dot hpb (hx j))))).add
      (hk.mul (((HasJet.dot hpa (hx i)).mul (HasJet.dot hpb (hx j))).add
        ((HasJet.dot hpb (hx i)).mul (HasJet.dot hpa (hx j)))))
  have hnorm : (scalar 4-k*k).value ≠ 0 := by
    change ((scalar 4).sub (k.mul k)).value ≠ 0
    simpa [k, a, b, dot3, sphere, scalar, Jet₂.sub, Jet₂.mul,
      (show ∀ x y : Jet₂, x+y=x.add y from fun _ _ => rfl),
      (show ∀ x y : Jet₂, x*y=x.mul y from fun _ _ => rfl), Jet₂.add] using h
  have hG : HasJet (fun t => if i.val/2 = j.val/2 then dot3 (colr t i) (colr t j) else 0)
      (if i.val/2 = j.val/2 then dot3 (col i) (col j) else scalar 0) := by
    split_ifs
    · exact HasJet.dot (hcol i) (hcol j)
    · exact HasJet.const 0
  exact (hG.sub (((HasJet.dot (hx i) (hx j)).add
    (haxis.mul (((HasJet.const 4).sub (hk.mul hk)).inv hnorm))).mul
      (HasJet.const (1/3)))).mul (HasJet.const (1/2))


open Matrix
open scoped Matrix

theorem sample_unit (c s u v t : ℝ) (hc : c^2+s^2=1) :
    (sample c s u v t).p ⬝ᵥ (sample c s u v t).p = 1 := by
  simp [sample, Matrix.vec3_dotProduct, chartComponent]
  have hr := Real.sq_sqrt (by positivity : 0 ≤ 1+(t*u)^2+(t*v)^2)
  field_simp
  grind

private theorem dot3_real (a b : Triple ℝ) : dot3 a b = a ⬝ᵥ b := by
  simp [dot3, Matrix.vec3_dotProduct, add_assoc]

private theorem cross3_real (a b : Triple ℝ) : cross3 a b = a ⨯₃ b := rfl

/-- Embedding the two coordinate columns from each sphere in the product tangent space. -/
def coordinateColumns (a b : RealSphereSample) : Fin 4 → Background.Total :=
  ![(a.dU,0),(a.dV,0),(0,b.dU),(0,b.dV)]

/-- The real-valued formula whose jets enter the Riemann computation is the
Cheeger metric evaluated on the coordinate derivative columns. -/
theorem realMetricRay_eq_metric {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (i j : Fin 4) (t : ℝ) :
    let a := sample 1 0 (d 0) (d 1) t
    let b := sample c s (d 2) (d 3) t
    let v := coordinateColumns a b
    realMetricRay c s d i j t =
      Background.metric (a.p,b.p) (t:=1) (by norm_num) (v i) (v j) := by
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
  rw [metric_axis_contraction p (sample_unit _ _ _ _ _ (by norm_num)) (sample_unit _ _ _ _ _ hc),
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
theorem metricJet_derivatives {c s : ℝ} (hc : c^2+s^2=1) (d : Vec) (i j : Fin 4) :
    let F := fun t =>
      let a := sample 1 0 (d 0) (d 1) t
      let b := sample c s (d 2) (d 3) t
      let w := coordinateColumns a b
      Background.metric (a.p,b.p) (t:=1) (by norm_num) (w i) (w j)
    (metricJet c s d i j).linear = deriv F 0 ∧
      (metricJet c s d i j).quadratic = iteratedDeriv 2 F 0 / 2 := by
  have hk : 4-c*c ≠ 0 := by nlinarith [sq_nonneg s]
  obtain ⟨f,hf,hjet⟩ := metricJet_correct hk d i j
  have he := funext (realMetricRay_eq_metric hc d i j)
  rw [← hjet]
  simp [ofSmooth, hf, he, iteratedDeriv_one]

end Petersen.Certificate.BackgroundJets
