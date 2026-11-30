import Petersen.CertificateJets
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Spatial jets of the normalized sphere chart (Appendix A.1)

Restricting the chart to the arbitrary line `(tu,tv)` gives all homogeneous
Taylor polynomials through degree two. The coordinate columns are first
differentiated in the full chart, then restricted to this line.
-/

noncomputable section
open scoped ContDiff
open Real
namespace Petersen.Certificate

structure Jet₂ where
  value : ℝ
  linear : ℝ
  quadratic : ℝ
deriving DecidableEq

namespace Jet₂

def add (a b : Jet₂) : Jet₂ := ⟨a.value+b.value, a.linear+b.linear, a.quadratic+b.quadratic⟩
def sub (a b : Jet₂) : Jet₂ := ⟨a.value-b.value, a.linear-b.linear, a.quadratic-b.quadratic⟩
def mul (a b : Jet₂) : Jet₂ :=
  ⟨a.value*b.value, a.linear*b.value+a.value*b.linear,
    a.quadratic*b.value+a.linear*b.linear+a.value*b.quadratic⟩

/-- The first three coefficients of a smooth scalar function on a coordinate line. -/
def ofSmooth (f : smoothAtZero) : Jet₂ :=
  ⟨PowerSeries.coeff 0 (taylor f), PowerSeries.coeff 1 (taylor f), PowerSeries.coeff 2 (taylor f)⟩

theorem ofSmooth_add (f g : smoothAtZero) : ofSmooth (f+g) = (ofSmooth f).add (ofSmooth g) := by
  simp [ofSmooth, add, map_add]

theorem ofSmooth_sub (f g : smoothAtZero) : ofSmooth (f-g) = (ofSmooth f).sub (ofSmooth g) := by
  simp [ofSmooth, sub, map_sub]

theorem ofSmooth_mul (f g : smoothAtZero) : ofSmooth (f*g) = (ofSmooth f).mul (ofSmooth g) := by
  simp only [ofSmooth, mul, map_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  norm_num [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  constructor <;> ring

def const (k : ℝ) : smoothAtZero := ⟨fun _ => k, (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => k) (0:ℝ))⟩
def param : smoothAtZero := ⟨id, (contDiffAt_id : ContDiffAt ℝ ∞ id (0:ℝ))⟩

@[simp] theorem ofSmooth_const (k : ℝ) : ofSmooth (const k) = ⟨k,0,0⟩ := by
  norm_num [ofSmooth, const, iteratedDeriv_const]

@[simp] theorem ofSmooth_param : ofSmooth param = ⟨0,1,0⟩ := by
  norm_num [ofSmooth, param, iteratedDeriv_id]

end Jet₂

open Jet₂

/-- Reciprocal length of the unnormalized chart point along a coordinate ray. -/
def radialScale (Q : ℝ) : smoothAtZero := ⟨fun t => (√(1+Q*t^2))⁻¹, by
  change ContDiffAt ℝ ∞ (fun t : ℝ => (√(1+Q*t^2))⁻¹) 0
  fun_prop (disch := norm_num)⟩

theorem radial_jet {Q : ℝ} (hQ : 0 ≤ Q) : ofSmooth (radialScale Q) = ⟨1,0,-Q/2⟩ := by
  have hfun : radialScale Q * radialScale Q * (const 1 + const Q * (param * param)) = const 1 := by
    apply Subtype.ext
    funext t
    change (√(1+Q*t^2))⁻¹*(√(1+Q*t^2))⁻¹*(1+Q*(t*t)) = 1
    have hp : 0 < 1 + Q*t^2 := by positivity
    have hs := Real.sq_sqrt hp.le
    field_simp
    nlinarith
  let j := ofSmooth (radialScale Q)
  have hv : j.value = 1 := by simp [j, ofSmooth, radialScale]
  have hj := congrArg ofSmooth hfun
  simp only [ofSmooth_mul, ofSmooth_add, ofSmooth_const, ofSmooth_param] at hj
  have hl := congrArg Jet₂.linear hj
  have hq := congrArg Jet₂.quadratic hj
  change (j.mul j |>.mul _).linear = _ at hl
  change (j.mul j |>.mul _).quadratic = _ at hq
  simp [mul, add, hv] at hl hq
  have hlin : j.linear = 0 := by linarith
  have hquad : j.quadratic = -Q/2 := by rw [hlin] at hq; linarith
  rcases he : j with ⟨v,l,q⟩
  change j = _
  rw [he] at hv hlin hquad ⊢
  simp only [Jet₂.mk.injEq]
  exact ⟨hv, hlin, hquad⟩

/-- One component of the normalized local parametrization. The parameters
`p, a, b` are the same components of the base point and the two frame vectors. -/
def chartComponent (p a b u v : ℝ) := (p+u*a+v*b) / √(1+u^2+v^2)

/-- Coordinate columns before any truncation, with the first input varying. -/
theorem chart_derivative (p a b u v : ℝ) :
    HasDerivAt (fun t => chartComponent p a b t v)
      (a/√(1+u^2+v^2) - (p+u*a+v*b)*u/(√(1+u^2+v^2))^3) u := by
  have hp : 0 < 1+u^2+v^2 := by positivity
  apply (((((hasDerivAt_id' u).mul_const a).const_add p).add_const (v*b)).div
    (((((hasDerivAt_id' u).pow 2).const_add 1).add_const (v^2)).sqrt hp.ne')
    (Real.sqrt_pos.mpr hp).ne').congr_deriv
  dsimp
  field_simp

/-- The second column follows by interchanging the tangent coordinates. -/
theorem chart_derivative_right (p a b u v : ℝ) :
    HasDerivAt (fun t => chartComponent p a b u t)
      (b/√(1+u^2+v^2) - (p+u*a+v*b)*v/(√(1+u^2+v^2))^3) v := by
  simpa [chartComponent, add_right_comm] using chart_derivative p b a v u


/-- Position component along the ray with tangent components `(u,v)`. -/
def chartRay (p a b u v : ℝ) : smoothAtZero :=
  radialScale (u^2+v^2) * (const p + param * const (u*a+v*b))

theorem chartRay_apply (p a b u v t : ℝ) :
    (chartRay p a b u v).val t = chartComponent p a b (t*u) (t*v) := by
  change (√(1+(u^2+v^2)*t^2))⁻¹*(p+t*(u*a+v*b)) = _
  unfold chartComponent
  rw [show 1+(t*u)^2+(t*v)^2 = 1+(u^2+v^2)*t^2 by ring, div_eq_mul_inv]
  ring

theorem chartRay_jet (p a b u v : ℝ) :
    ofSmooth (chartRay p a b u v) =
      ⟨p, u*a+v*b, -(u^2+v^2)*p/2⟩ := by
  simp [chartRay, ofSmooth_mul, ofSmooth_add, radial_jet (by positivity : 0 ≤ u^2+v^2),
    mul, add]
  ring

/-- The first derivative column along the same ray. -/
def columnRay (p a b u v : ℝ) : smoothAtZero :=
  let r := radialScale (u^2+v^2)
  r * const a - (r*r*r) * (param*const u) * (const p + param*const (u*a+v*b))

theorem columnRay_apply (p a b u v t : ℝ) :
    (columnRay p a b u v).val t = deriv (fun x => chartComponent p a b x (t*v)) (t*u) := by
  rw [(chart_derivative p a b (t*u) (t*v)).deriv]
  change (√(1+(u^2+v^2)*t^2))⁻¹*a - _ = _
  change _ - ((√(1+(u^2+v^2)*t^2))⁻¹*(√(1+(u^2+v^2)*t^2))⁻¹*
    (√(1+(u^2+v^2)*t^2))⁻¹)*(t*u)*(p+t*(u*a+v*b)) = _
  rw [show 1+(t*u)^2+(t*v)^2 = 1+(u^2+v^2)*t^2 by ring]
  simp only [div_eq_mul_inv]
  ring

theorem columnRay_jet (p a b u v : ℝ) :
    ofSmooth (columnRay p a b u v) =
      ⟨a, -u*p, -(u^2+v^2)*a/2-u*(u*a+v*b)⟩ := by
  simp [columnRay, ofSmooth_mul, ofSmooth_sub, ofSmooth_add,
    radial_jet (by positivity : 0 ≤ u^2+v^2), mul, sub, add]
  ring

end Petersen.Certificate
