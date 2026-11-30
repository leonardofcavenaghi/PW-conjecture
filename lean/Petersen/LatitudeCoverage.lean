import Petersen.LatitudeRotation
import Petersen.LatitudeTimeHessian

/-! # Coverage of nearby actual planes by rotated intrinsic latitude slices -/

noncomputable section
namespace Petersen.Background.LatitudeSlice
open Matrix Submodule Filter Topology
open scoped Matrix ContDiff

theorem Axes.linear_p (F : Axes) : F.linear ![1,0,0] = F.p := by simp [Axes.linear]
theorem Axes.linear_a (F : Axes) : F.linear ![0,1,0] = F.a := by simp [Axes.linear]
theorem Axes.linear_b (F : Axes) : F.linear ![0,0,1] = F.b := by simp [Axes.linear]

private theorem inverse_latitude {k l : ℝ} (hk : 0<k) (hc : k^2+l^2=1) :
    let d := l/(1+k)
    |d|<1 ∧ horizontal d=k ∧ height d=l := by
  have hn : 0<1+k := by linarith
  have hD : (1+k)^2+l^2 ≠ 0 := by positivity
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [abs_div,abs_of_pos hn,div_lt_one hn,abs_lt]
    constructor <;> nlinarith only [hc,hn,hk,sq_nonneg (l-1),sq_nonneg (l+1)]
  · unfold horizontal
    field_simp [hn.ne',hD]
    grind only
  · unfold height
    field_simp [hn.ne',hD]
    grind only

/-- Cartesian components of the second point in the oriented moving axes. -/
def localLongitude (p b q : Vec) : ℝ × ℝ × ℝ :=
  let A := q ⬝ᵥ p
  let B := q ⬝ᵥ (b ⨯₃ p)
  let k := √(A^2+B^2)
  (A/k,B/k,(q ⬝ᵥ b)/(1+k))

/-- Away from the poles of a moving axis, the actual second sphere point
and its oriented tangent basis are those of the standard latitude chart. -/
theorem Axes.longitude_latitude_explicit (F : Axes) (q : Vec) (hq : lengthSq q=1)
    (hb : lengthSq (unitVec (F.b ⨯₃ q))=1) :
    let (c,s,d) := localLongitude F.p F.b q
    c^2+s^2=1 ∧ |d|<1 ∧
      F.linear (point c s (horizontal d) (height d)).2=q ∧
      F.linear ![-s,c,0]=unitVec (F.b ⨯₃ q) ∧
      F.linear ![-height d*c,-height d*s,horizontal d]=q ⨯₃ unitVec (F.b ⨯₃ q) := by
  obtain ⟨v,rfl⟩ := F.linear_bijective.2 q
  let A := v 0
  let B := v 1
  let l := v 2
  let k := √(A^2+B^2)
  have hsum : A^2+B^2+l^2=1 := by
    change F.linear v ⬝ᵥ F.linear v=1 at hq
    rw [F.preserves_dot,Matrix.vec3_dotProduct] at hq
    dsimp [A,B,l]; nlinarith only [hq]
  have hcross : F.b ⨯₃ F.linear v = F.linear ![-B,A,0] := by
    rw [← F.linear_b,← F.preserves_cross]
    congr 1
    ext i; fin_cases i <;> simp [cross_apply,A,B]
  have hsq : lengthSq (F.b ⨯₃ F.linear v) = A^2+B^2 := by
    rw [hcross,lengthSq,F.preserves_dot]
    simp [pow_two,add_comm]
  have hk2 : k^2=A^2+B^2 := Real.sq_sqrt (by positivity)
  have hk : 0<k := by
    apply Real.sqrt_pos.mpr
    by_contra! he
    have hz : A^2+B^2=0 := by nlinarith only [he,sq_nonneg A,sq_nonneg B]
    rw [unitVec,hsq,hz] at hb
    norm_num [lengthSq] at hb
  let c := A/k
  let s := B/k
  have hcs : c^2+s^2=1 := by dsimp [c,s]; field_simp [hk.ne']; nlinarith only [hk2]
  have hkl : k^2+l^2=1 := by rw [hk2,hsum]
  let d := l/(1+k)
  obtain ⟨hd,hd₁,hd₂⟩ := inverse_latitude hk hkl
  have hv : (point c s k l).2 = v := by
    ext i; fin_cases i <;> simp [point,c,s,A,B,l,← mul_div_assoc,hk.ne']
  have hazi : F.linear ![-s,c,0] = unitVec (F.b ⨯₃ F.linear v) := by
    rw [unitVec,hsq,hcross,← F.linear.map_smul]
    congr 1
    ext i; fin_cases i <;> simp [s,c,k,div_eq_inv_mul]
  have hc₀ : F.linear v ⬝ᵥ F.p = A := by
    rw [← F.linear_p,F.preserves_dot]
    simp [A,dotProduct,Fin.sum_univ_three]
  have hc₁ : F.linear v ⬝ᵥ (F.b ⨯₃ F.p) = B := by
    change F.linear v ⬝ᵥ F.a = B
    rw [← F.linear_a,F.preserves_dot]
    simp [B,dotProduct,Fin.sum_univ_three]
  have hc₂ : F.linear v ⬝ᵥ F.b = l := by
    rw [← F.linear_b,F.preserves_dot]
    simp [l,dotProduct,Fin.sum_univ_three]
  have hloc : localLongitude F.p F.b (F.linear v) = (c,s,d) := by
    simp only [localLongitude,hc₀,hc₁,hc₂]; rfl
  rw [hloc]
  refine ⟨hcs,hd,?_,hazi,?_⟩
  · rw [show horizontal d=k from hd₁,show height d=l from hd₂,hv]
  · rw [show height d=l from hd₂,show horizontal d=k from hd₁,← hazi,← F.preserves_cross,← hv]
    congr 1
    ext i; fin_cases i <;> simp [point,cross_apply]
    grind only

/-- Away from the poles of a moving axis, the actual second sphere point
and its oriented tangent basis are those of the standard latitude chart. -/
theorem Axes.longitude_latitude (F : Axes) (q : Vec) (hq : lengthSq q=1)
    (hb : lengthSq (unitVec (F.b ⨯₃ q))=1) :
    ∃ c s d : ℝ, c^2+s^2=1 ∧ |d|<1 ∧
      F.linear (point c s (horizontal d) (height d)).2=q ∧
      F.linear ![-s,c,0]=unitVec (F.b ⨯₃ q) ∧
      F.linear ![-height d*c,-height d*s,horizontal d]=q ⨯₃ unitVec (F.b ⨯₃ q) := by
  let l := localLongitude F.p F.b q
  exact ⟨l.1,l.2.1,l.2.2,F.longitude_latitude_explicit q hq hb⟩

/-- Every sufficiently nearby valid tangent frame is represented by a rotated
standard latitude slice with the same base and the same two-plane. -/
theorem nearby_rotated_slice {c₀ s₀ : ℝ} (h₀ : c₀^2+s₀^2=1) :
    ∀ᶠ f in 𝓝 (centerFrame c₀ s₀), lengthSq f.1.1=1 → lengthSq f.1.2=1 →
      tangent f.1 f.2.1 → tangent f.1 f.2.2 →
      ∃ (F : Axes) (c s : ℝ) (z : Normal), c^2+s^2=1 ∧ |z 0|<1 ∧
        let R := BackgroundCurvature.ambientTotal F.rotation
        let k := horizontal (z 0)
        let l := height (z 0)
        R (point c s k l) = f.1 ∧ span ℝ {R (first c s k l (z 2)),R (second c s k l (z 1) (z 3))} =
          span ℝ {f.2.1,f.2.2} := by
  obtain ⟨b,_,_,he⟩ := nearby_normal_graph h₀
  filter_upwards [he] with f hf
  intro hp hq hx hy
  obtain ⟨hb,hper,hunit,u,v,w,hspan⟩ := hf hp hq hx hy
  let F : Axes := ⟨f.1.1,b f,hp,hb,hper⟩
  obtain ⟨c,s,d,hcs,hd,hpoint,hazi,hn⟩ := F.longitude_latitude f.1.2 hq hunit
  let R := BackgroundCurvature.ambientTotal F.rotation
  have hR (x : Total) : R x = (F.linear x.1,F.linear x.2) := Prod.ext (F.ambient_rotation _) (F.ambient_rotation _)
  refine ⟨F,c,s,![d,u,v,w],hcs,hd,?_,?_⟩
  · change R (point c s (horizontal d) (height d))=f.1
    rw [hR]
    exact Prod.ext F.linear_p hpoint
  · change span ℝ {R (first c s (horizontal d) (height d) v),R (second c s (horizontal d) (height d) u w)}=_
    rw [hR,hR]
    simp only [first,second,map_smul,map_add,F.linear_a,F.linear_b,hazi,hn]
    exact hspan.symm

end Petersen.Background.LatitudeSlice
