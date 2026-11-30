import Petersen.CertificateMetricRay
import Petersen.CertificatePerturbationJets

/-! # Spatial jets of the four normalized first perturbations -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂
open Matrix
open scoped Matrix

/-- The same four tensor contractions over either real functions or spatial jets. -/
def firstContraction {T : Type*} [Add T] [Sub T] [Mul T] (C : Channel) (k : T)
    (S : ℝ → T) (pa pb : Triple T) (K V : Triple T → Fin 4 → T) (i j : Fin 4) :=
  let ez : Triple T := ![S 0,S 0,S 1]
  let sym (u v : Fin 4 → T) := (u i*v j + u j*v i)*S (1/2)
  match C with
  | .A => sym (V pa) (fun r => S (129/20)*K ez r - S (69/10)*V ez r)
  | .B => S 10*sym (K pb) (V ez) - k*sym (V pa) (fun r => S (9/2)*K ez r - S (11/2)*V ez r)
  | .axisX => K ez i*K ez j + sym (K ![S 1,S 0,S 0]) (V ez)
  | .axisY => K ez i*K ez j + sym (K ![S 0,S 1,S 0]) (V ez)

/-- Spatial coefficient of the normalized tensor built out of the actual
musical duals of the diagonal and second-factor rotation fields. -/
def realFirstRay (C : Channel) (c s : ℝ) (d : Vec) (i j : Fin 4) (t : ℝ) :=
  let a := sample 1 0 (d 0) (d 1) t
  let b := sample c s (d 2) (d 3) t
  let p : Background.Total := (a.p,b.p)
  let v := coordinateColumns a b
  let K w r := Background.metric p (t:=1) (by norm_num) (v r) (Background.rotation p w)
  let V w r := Background.metric p (t:=1) (by norm_num) (v r) (0, w ⨯₃ p.2)
  firstContraction C (dot3 a.p b.p) id a.p b.p K V i j

private def axisPair {T : Type*} [Add T] [Mul T] [Sub T] (S : ℝ → T) (inv : T → T)
    (pa pb v w : Triple T) :=
  let k := dot3 pa pb
  (dot3 v w + axisCorrection (S 2) k pa pb v w * inv (S 4-k*k))*S (1/3)

private theorem firstContraction_jet {C : Channel} {i j : Fin 4}
    {pa pb : ℝ → Triple ℝ} {a b : Triple Jet₂}
    {K V : ℝ → Triple ℝ → Fin 4 → ℝ} {Kj Vj : Triple Jet₂ → Fin 4 → Jet₂}
    (ha : ∀ n, HasJet (fun t => pa t n) (a n)) (hb : ∀ n, HasJet (fun t => pb t n) (b n))
    (hK : ∀ (w : ℝ → Triple ℝ) (W : Triple Jet₂), (∀ n, HasJet (fun t => w t n) (W n)) →
      ∀ r, HasJet (fun t => K t (w t) r) (Kj W r))
    (hV : ∀ (w : ℝ → Triple ℝ) (W : Triple Jet₂), (∀ n, HasJet (fun t => w t n) (W n)) →
      ∀ r, HasJet (fun t => V t (w t) r) (Vj W r)) :
    HasJet (fun t => firstContraction C (dot3 (pa t) (pb t)) id (pa t) (pb t) (K t) (V t) i j)
      (firstContraction C (dot3 a b) scalar a b Kj Vj i j) := by
  have hconst (x y z : ℝ) (n : Fin 3) :
      HasJet (fun _ => ![x,y,z] n) (![scalar x,scalar y,scalar z] n) := by
    fin_cases n <;> exact HasJet.const _
  have kZ := hK (fun _ => ![0,0,1]) _ (hconst 0 0 1)
  have vZ := hV (fun _ => ![0,0,1]) _ (hconst 0 0 1)
  have kX := hK (fun _ => ![1,0,0]) _ (hconst 1 0 0)
  have kY := hK (fun _ => ![0,1,0]) _ (hconst 0 1 0)
  have vA := hV pa a ha
  have kB := hK pb b hb
  have hdot := HasJet.dot ha hb
  cases C <;> dsimp only [firstContraction, id_eq] <;>
    repeat' first
      | assumption | exact HasJet.const _ | exact kZ _ | exact vZ _ | exact kX _ | exact kY _
      | exact vA _ | exact kB _ | apply HasJet.add | apply HasJet.sub | apply HasJet.mul

private theorem dot_eq (a b : Triple ℝ) : dot3 a b = a ⬝ᵥ b := by
  simp [dot3, Matrix.vec3_dotProduct, add_assoc]

private theorem pair_axis_eq (p : Background.Total) (ha : p.1 ⬝ᵥ p.1 = 1)
    (hb : p.2 ⬝ᵥ p.2 = 1) (v w : Triple ℝ) :
    axisPair id Inv.inv p.1 p.2 v w =
      w ⬝ᵥ (Background.axisEquiv p (t:=1) (by norm_num)).symm v := by
  rw [axisInverse_pair p ha hb]
  simp [axisPair, axisCorrection, dot_eq, div_eq_mul_inv, sq, dotProduct_comm v w]
  ring_nf
  simp

set_option maxHeartbeats 1000000 in
/-- Each prescribed first perturbation used in the appendix has the computed
spatial two-jet on every coordinate ray at every angle. -/
theorem firstTensor_correct {c s : ℝ} (hc : c^2+s^2=1) (C : Channel) (d : Vec) (i j : Fin 4) :
    HasJet (realFirstRay C c s d i j) (firstTensor C c s d i j) := by
  let a := sphere 1 0 (d 0) (d 1)
  let b := sphere c s (d 2) (d 3)
  let ar := sample 1 0 (d 0) (d 1)
  let br := sample c s (d 2) (d 3)
  let col : Fin 4 → Triple Jet₂ := ![a.dU,a.dV,b.dU,b.dV]
  let colr : ℝ → Fin 4 → Triple ℝ := fun t => ![(ar t).dU,(ar t).dV,(br t).dU,(br t).dV]
  let p : Fin 4 → Triple Jet₂ := ![a.p,a.p,b.p,b.p]
  let pr : ℝ → Fin 4 → Triple ℝ := fun t => ![(ar t).p,(ar t).p,(br t).p,(br t).p]
  let mom (r : Fin 4) := cross3 (p r) (col r)
  let P (t : ℝ) : Background.Total := ((ar t).p,(br t).p)
  let X (t : ℝ) := coordinateColumns (ar t) (br t)
  have hpa (n) : HasJet (fun t => (ar t).p n) (a.p n) := (sample_jets _ _ _ _ _).1
  have hpb (n) : HasJet (fun t => (br t).p n) (b.p n) := (sample_jets _ _ _ _ _).1
  have hcol (r : Fin 4) (n) : HasJet (fun t => colr t r n) (col r n) := by
    fin_cases r
    · exact (sample_jets _ _ _ _ _).2.1
    · exact (sample_jets _ _ _ _ _).2.2
    · exact (sample_jets _ _ _ _ _).2.1
    · exact (sample_jets _ _ _ _ _).2.2
  have hpoint (r : Fin 4) (n) : HasJet (fun t => pr t r n) (p r n) := by
    fin_cases r <;> first | exact hpa _ | exact hpb _
  have hm (t : ℝ) (r : Fin 4) : Background.momentum (P t) (X t r) = cross3 (pr t r) (colr t r) := by
    fin_cases r <;> simp [Background.momentum, X, P, coordinateColumns, colr, pr,
      (show ∀ a b : Triple ℝ, cross3 a b = a ⨯₃ b from fun _ _=>rfl)]
  have hx (r : Fin 4) (n) : HasJet (fun t => Background.momentum (P t) (X t r) n) (mom r n) := by
    simp only [hm]
    exact HasJet.cross (hpoint r) (hcol r) n
  let k := dot3 a.p b.p
  have hk := HasJet.dot hpa hpb
  have hnorm : (scalar 4-k*k).value ≠ 0 := by
    change ((scalar 4).sub (k.mul k)).value ≠ 0
    have hn : 4-c*c ≠ 0 := by nlinarith [sq_nonneg s]
    simpa [k,a,b,dot3,sphere,scalar,Jet₂.sub,Jet₂.mul,
      (show ∀ x y : Jet₂, x+y=x.add y from fun _ _=>rfl),
      (show ∀ x y : Jet₂, x*y=x.mul y from fun _ _=>rfl),Jet₂.add] using hn
  have pairJ (r : Fin 4) (w : ℝ → Triple ℝ) (W : Triple Jet₂)
      (hW : ∀ n, HasJet (fun t => w t n) (W n)) :
      HasJet (fun t => w t ⬝ᵥ (Background.axisEquiv (P t) (t:=1) (by norm_num)).symm
        (Background.momentum (P t) (X t r)))
        (axisPair scalar reciprocal a.p b.p (mom r) W) := by
    simp only [← pair_axis_eq (P _) (sample_unit _ _ _ _ _ (by norm_num)) (sample_unit _ _ _ _ _ hc)]
    have A := ((HasJet.dot hpa (hx r)).mul (HasJet.dot hpa hW)).add
      ((HasJet.dot hpb (hx r)).mul (HasJet.dot hpb hW))
    have B := ((HasJet.dot hpa (hx r)).mul (HasJet.dot hpb hW)).add
      ((HasJet.dot hpb (hx r)).mul (HasJet.dot hpa hW))
    have D := (((HasJet.const 2).mul A).add (hk.mul B)).mul
      (((HasJet.const 4).sub (hk.mul hk)).inv hnorm)
    exact (((HasJet.dot (hx r) hW).add D).mul (HasJet.const (1/3)))
  let Kj w r := axisPair scalar reciprocal a.p b.p (mom r) w * scalar (1/2)
  let Vj (w : Triple Jet₂) (r : Fin 4) := ((if r.val≥2 then dot3 (mom r) w else scalar 0) -
    axisPair scalar reciprocal a.p b.p (mom r) (fun n=> w n-dot3 b.p w*b.p n))*scalar (1/2)
  let Kr t w r := Background.metric (P t) (t:=1) (by norm_num) (X t r) (Background.rotation (P t) w)
  let Vr t w r := Background.metric (P t) (t:=1) (by norm_num) (X t r) (0, w ⨯₃ (P t).2)
  change HasJet (fun t => firstContraction C _ id _ _ (Kr t) (Vr t) i j) _
  have he : firstTensor C c s d i j = firstContraction C k scalar a.p b.p Kj Vj i j := by
    cases C <;> rfl
  rw [he]
  apply firstContraction_jet hpa hpb
  · intro w W hW r
    dsimp only [Kr]
    simp only [metric_rotation,div_eq_mul_inv]
    simpa only [Kj, div_eq_mul_inv, one_mul] using (pairJ r w W hW).mul (HasJet.const (1/2))
  · intro w W hW r
    have hu t : (P t).2 ⬝ᵥ (P t).2 = 1 := sample_unit _ _ _ _ t hc
    dsimp only [Vr]
    simp only [metric_vertical (P _) (hu _)]
    let ur (t : ℝ) := w t - (w t ⬝ᵥ (P t).2) • (P t).2
    let uj := fun n => W n - dot3 b.p W*b.p n
    have hU (n) : HasJet (fun t => ur t n) (uj n) := by
      simp only [ur, ← dot_eq, show ∀ t, dot3 (w t) (P t).2 = dot3 (P t).2 (w t) by
        intro t; simp only [dot_eq, dotProduct_comm (w t)]]
      exact (hW n).sub ((HasJet.dot hpb hW).mul (hpb n))
    have hS : HasJet (fun t => ((P t).2 ⨯₃ (X t r).2) ⬝ᵥ w t)
        (if r.val≥2 then dot3 (mom r) W else scalar 0) := by
      fin_cases r
      · simpa [X, coordinateColumns] using HasJet.const 0
      · simpa [X, coordinateColumns] using HasJet.const 0
      · simpa [Background.momentum, dot_eq, P, X, coordinateColumns, pr, colr,
          (show ∀ a b : Triple ℝ, cross3 a b = a ⨯₃ b from fun _ _=>rfl)] using HasJet.dot (hx 2) hW
      · simpa [Background.momentum, dot_eq, P, X, coordinateColumns, pr, colr,
          (show ∀ a b : Triple ℝ, cross3 a b = a ⨯₃ b from fun _ _=>rfl)] using HasJet.dot (hx 3) hW
    simpa only [Vj, ur, uj, div_eq_mul_inv, one_mul] using (hS.sub (pairJ r ur uj hU)).mul (HasJet.const (1/2))

end Petersen.Certificate.BackgroundJets
