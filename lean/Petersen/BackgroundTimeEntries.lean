import Petersen.BackgroundTimeMetric
import Petersen.CheegerCurvatureEntries

/-! # The background curvature components at arbitrary positive Cheeger time -/

noncomputable section
namespace Petersen.BackgroundTime
open Certificate Certificate.BackgroundJets
open Certificate.CheegerCurvature (Ax Ix pairs area axisMomentum Forms wedgeSign)

def dMetric (a c s : ℝ) (i j k : Fin 4) : ℝ :=
  (metricJet a c s (basisDir k) i j).linear

def ddMetric (a c s : ℝ) (i j k l : Fin 4) : ℝ :=
  (metricJet a c s (basisDir k+basisDir l) i j).quadratic -
    (metricJet a c s (basisDir k) i j).quadratic - (metricJet a c s (basisDir l) i j).quadratic

def gamma (a c s : ℝ) (i j k : Fin 4) : ℝ :=
  (dMetric a c s j k i+dMetric a c s i k j-dMetric a c s i j k)/2

def cometric (a c s : ℝ) (i j : Fin 4) : ℝ :=
  let axes : Fin 4 → Ax := ![![0,0,1],![0,-1,0],![0,0,1],![s,-c,0]]
  2*((if i=j then 1 else 0)+time a*dot3 (axes i) (axes j))

def riemann (a c s : ℝ) (i j k l : Fin 4) : ℝ :=
  (ddMetric a c s i l j k + ddMetric a c s j k i l -
    ddMetric a c s i k j l - ddMetric a c s j l i k)/2 +
  ∑ m, ∑ n, cometric a c s m n *
    (gamma a c s i l m * gamma a c s j k n - gamma a c s i k m * gamma a c s j l n)

def flat (a c : ℝ) (x : Certificate.Vec) : Certificate.Vec :=
  ![(a*x 0-x 2)/(a+1),(a-1)*(a*x 1-c*x 3)/(a*a-c*c),
    (a*x 2-x 0)/(a+1),(a-1)*(a*x 3-c*x 1)/(a*a-c*c)]

def frameForms (a c s : ℝ) (x y : Certificate.Vec) : Forms :=
  let u := area x y 0 1
  let v := area x y 2 3
  let l := cross3 (axisMomentum c s x) (axisMomentum c s y)
  ⟨u,v,l,![2*(u+c*v)+time a*l 0,2*s*v+time a*l 1,time a*l 2]⟩

def columnForms (a c s : ℝ) (i : Ix) : Forms :=
  frameForms a c s (flat a c (basisDir (pairs i).1)) (flat a c (basisDir (pairs i).2))

def axisPair (a c s : ℝ) (u v : Ax) : ℝ :=
  (dot3 u v + axisCorrection a c ![1,0,0] ![c,s,0] u v/(a*a-c*c))/(a+1)

def pairing (a c s : ℝ) (f g : Forms) :=
  (f.first*g.first + f.second*g.second + (time a)^3 * dot3 f.lie g.lie/4 +
    3*axisPair a c s f.vertical g.vertical/4)/2

def wedgeCorrection (a c : ℝ) : ℝ := a*c*(a-1)^2/(2*(a*a-c*c)^2)

set_option maxHeartbeats 55000000 in
/-- The sectional tensor differs from the horizontal curvature formula by the
displayed multiple of the volume form, for every positive Cheeger time. -/
theorem riemann_entry {a c s : ℝ} (ha : 1<a) (hc : c^2+s^2=1) (i j : Ix) :
    riemann a c s (pairs i).1 (pairs i).2 (pairs j).1 (pairs j).2 =
      pairing a c s (columnForms a c s i) (columnForms a c s j) - wedgeSign i j*wedgeCorrection a c := by
  generalize hD : a*a-c*c = D
  have hd : 0<D := hD ▸ denom_pos ha (by nlinarith [sq_nonneg s])
  have hA : a+1 ≠ 0 := by linarith
  have hB : a-1 ≠ 0 := by linarith
  fin_cases i <;> fin_cases j <;>
    simp [pairs,pairing,columnForms,frameForms,flat,axisMomentum,area,axisPair,wedgeSign,wedgeCorrection,
    riemann,ddMetric,Fin.sum_univ_succ,cometric,gamma,dMetric,metricJet,sphere,basisDir,cross3,dot3,axisCorrection,
    BackgroundJets.scalar,reciprocal,time,
    (show ∀ u v : Jet₂, u+v=u.add v from fun _ _=>rfl),
    (show ∀ u v : Jet₂, u*v=u.mul v from fun _ _=>rfl),
    (show ∀ u v : Jet₂, u-v=u.sub v from fun _ _=>rfl),Jet₂.add,Jet₂.sub,Jet₂.mul,hD] <;>
    field_simp [hd.ne',hA,hB] <;> grind only
end Petersen.BackgroundTime
