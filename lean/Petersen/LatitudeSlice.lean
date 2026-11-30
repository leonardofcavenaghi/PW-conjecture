import Petersen.ZeroPlaneEstimate
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A transverse family at the exceptional zero planes

Use the latitude of the second point as one variable and three plane-graph
entries as the others. The bracket energy controls all four uniformly,
even when the two initial sphere points coincide or are antipodal.
-/

noncomputable section
open Matrix
open scoped Matrix
namespace Petersen.Background.LatitudeSlice

def point (c s k l : ℝ) : Total := (![1,0,0], ![k*c,k*s,l])
def first (c s k l v : ℝ) : Total := (![0,1,0],v • ![-l*c,-l*s,k])
def second (c s k l u w : ℝ) : Total :=
  (u • ![0,0,1], ![-s,c,0] + w • ![-l*c,-l*s,k])

private theorem sqsum {c s A B : ℝ} (h : c^2+s^2=1) :
    (A*c-B*s)^2+(A*s+B*c)^2 = A^2+B^2 := by
  linear_combination (A^2+B^2)*h

theorem valid_frame {c s k l : ℝ} (h : c^2+s^2=1) (hl : k^2+l^2=1) (u v w : ℝ) :
    lengthSq (point c s k l).1 = 1 ∧ lengthSq (point c s k l).2 = 1 ∧
    tangent (point c s k l) (first c s k l v) ∧
    tangent (point c s k l) (second c s k l u w) := by
  simp [point,first,second,lengthSq,tangent]
  constructor
  · linear_combination k^2*h+hl
  constructor <;> grind only

theorem energy_formula {c s k l : ℝ} (h : c^2+s^2=1) (hk : k^2+l^2=1) (u v w : ℝ) :
    bracketEnergy (point c s k l) (first c s k l v) (second c s k l u w) (1/4) =
      u^2+v^2+((c*u+w-v*k)^2+(s*u+l)^2*(1+v^2))/4 := by
  let A := c*u+w-v*k
  let B := -(s*u+l)
  have hp : momentum (point c s k l) (first c s k l v) = ![v*s,-v*c,1] := by
    ext i
    fin_cases i <;> simp [momentum,point,first,crossProduct] <;> grind only
  have hq : momentum (point c s k l) (second c s k l u w) =
      ![-l*c+w*s,-u-l*s-w*c,k] := by
    ext i
    fin_cases i <;> simp [momentum,point,second,crossProduct] <;> grind only
  have hc : momentum (point c s k l) (first c s k l v) ⨯₃
      momentum (point c s k l) (second c s k l u w) =
        ![A*c-B*s,A*s+B*c,v*B] := by
    rw [hp,hq]
    ext i
    fin_cases i <;> simp [A,B,crossProduct] <;> grind only
  have h₁ : (first c s k l v).1 ⨯₃ (second c s k l u w).1 = ![u,0,0] := by
    ext i
    fin_cases i <;> simp [first,second,crossProduct]
  have h₂ : (first c s k l v).2 ⨯₃ (second c s k l u w).2 = -v • (point c s k l).2 := by
    ext i
    fin_cases i <;> simp [first,second,point,crossProduct] <;> grind only
  simp only [bracketEnergy]
  rw [h₁,h₂,hc,smul_dotProduct,dotProduct_smul]
  have hunit : (point c s k l).2 ⬝ᵥ (point c s k l).2 = 1 := (valid_frame h hk u v w).2.1
  rw [hunit]
  simp only [dotProduct,Fin.sum_univ_three,smul_eq_mul]
  change (u*u+0*0+0*0)+(-v)*((-v)*1)+(1/4:ℝ)*
    ((A*c-B*s)*(A*c-B*s)+(A*s+B*c)*(A*s+B*c)+(v*B)*(v*B)) = _
  have he := sqsum (A := A) (B := B) h
  dsimp [A,B] at *
  linarith only [he]

/-- The constant is independent of the relative phase, with no inverse
powers of the sine. The latitude variable is the actual height of the
second point, so all four directions occur on an equal footing. -/
theorem energy_controls_normal {c s k l : ℝ} (h : c^2+s^2=1) (hk : k^2+l^2=1)
    (u v w : ℝ) :
    l^2+u^2+v^2+w^2 ≤
      12 * bracketEnergy (point c s k l) (first c s k l v) (second c s k l u w) (1/4) := by
  rw [energy_formula h hk]
  let A := c*u+w-v*k
  let B := s*u+l
  have hw : w^2 ≤ 3*(A^2+(c*u)^2+(v*k)^2) := by
    have he : w = A-c*u+v*k := by dsimp [A]; ring
    calc w^2 = (A-c*u+v*k)^2 := congrArg (·^2) he
         _ ≤ _ := by nlinarith only [sq_nonneg (A+c*u),sq_nonneg (A-v*k),sq_nonneg (c*u+v*k)]
  have hl : l^2 ≤ 2*(B^2+(s*u)^2) := by
    dsimp [B]; nlinarith only [sq_nonneg (l+2*s*u)]
  have hku : (v*k)^2 ≤ v^2 := by
    nlinarith only [mul_nonneg (sq_nonneg v) (show 0 ≤ 1-k^2 by linarith [sq_nonneg l])]
  have hcs : (c*u)^2+(s*u)^2=u^2 := by linear_combination u^2*h
  change l^2+u^2+v^2+w^2 ≤ 12*(u^2+v^2+(A^2+B^2*(1+v^2))/4)
  nlinarith only [hw,hl,hku,hcs,sq_nonneg (s*u),sq_nonneg u,sq_nonneg v,sq_nonneg B,sq_nonneg (B*v)]

end Petersen.Background.LatitudeSlice
