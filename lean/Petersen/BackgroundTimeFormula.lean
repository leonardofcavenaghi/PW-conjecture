import Petersen.BackgroundTimeChart
import Petersen.BackgroundCurvatureFormula

/-! # The intrinsic horizontal curvature formula at all positive Cheeger times -/

noncomputable section
namespace Petersen.BackgroundTime
open Certificate Certificate.BackgroundJets BackgroundCurvature Matrix
open Certificate.CheegerCurvature (Ix Ax Forms pairs wedgeSign wedge_zero area combine embed axisMomentum
  embed_tangent embed_momentum)
open scoped Matrix ContDiff

private theorem combine_pairing_left (a c s : ℝ) (I : Finset Ix) (m : Ix → ℝ) (f : Ix → Forms)
    (g : Forms) : pairing a c s (combine I m f) g = ∑ i ∈ I, m i*pairing a c s (f i) g := by
  induction I using Finset.induction_on with
  | empty => simp [pairing,combine,axisPair,axisCorrection,dot3]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,← ih]
    simp [pairing,combine,axisPair,axisCorrection,dot3,Finset.sum_insert hi]
    ring

private theorem pairing_comm (a c s : ℝ) (f g : Forms) : pairing a c s f g = pairing a c s g f := by
  simp [pairing,axisPair,axisCorrection,dot3]; ring

private theorem combine_pairing (a c s : ℝ) (m : Ix → ℝ) (f : Ix → Forms) :
    pairing a c s (combine Finset.univ m f) (combine Finset.univ m f) =
      ∑ i : Ix, ∑ j : Ix, m i*m j*pairing a c s (f i) (f j) := by
  rw [combine_pairing_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [pairing_comm,combine_pairing_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pairing_comm a c s (f j)]; ring

set_option maxHeartbeats 6000000 in
private theorem combine_forms (a c s : ℝ) (x y : Certificate.Vec) :
    combine Finset.univ (fun i => area x y (pairs i).1 (pairs i).2) (columnForms a c s) =
      frameForms a c s (flat a c x) (flat a c y) := by
  apply Forms.mk.injEq .. |>.mpr
  dsimp only [combine,frameForms]
  refine ⟨?_,?_,?_,?_⟩
  all_goals first | (funext k; fin_cases k) | skip
  all_goals simp [Fin.sum_univ_succ,pairs,area,columnForms,frameForms,axisMomentum,flat,basisDir,cross3]
  all_goals ring

/-- Exact horizontal curvature identity at t=1 for every chart tangent pair. -/
theorem chartNumerator_eq {a c s : ℝ} (ha : 1<a) (h : c^2+s^2=1) (x y : Certificate.Vec) :
    chartNumerator a c s x y =
      pairing a c s (frameForms a c s (flat a c x) (flat a c y)) (frameForms a c s (flat a c x) (flat a c y)) := by
  let m (i : Ix) := area x y (pairs i).1 (pairs i).2
  rw [← combine_forms,combine_pairing]
  unfold chartNumerator
  change (∑ i : Ix, ∑ j : Ix, m i*m j*_) = _
  calc
    _ = (∑ i : Ix, ∑ j : Ix, m i*m j*pairing a c s (columnForms a c s i) (columnForms a c s j)) -
        (∑ i : Ix, ∑ j : Ix, m i*m j*wedgeSign i j)*wedgeCorrection a c := by
      simp only [Finset.sum_mul,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [riemann_entry ha h]; ring
    _ = _ := by rw [show (∑ i : Ix, ∑ j : Ix, m i*m j*wedgeSign i j) = 0 from wedge_zero x y]; ring


theorem flat_cometric {a c s : ℝ} (ha : 1<a) (hc : c^2+s^2=1) (x : Coords) :
    Background.cometricHalf (CheegerCurvature.center c s) (time a) (embed c s (flat a c x)) = embed c s x := by
  generalize hD : a*a-c*c = D
  have hd : 0<D := hD ▸ denom_pos ha (by nlinarith [sq_nonneg s])
  have hA : a+1 ≠ 0 := by linarith
  have hB : a-1 ≠ 0 := by linarith
  change embed c s (flat a c x) + time a • Background.rotation (CheegerCurvature.center c s)
    (Background.momentum _ (embed c s (flat a c x))) = _
  rw [embed_momentum hc]
  ext i <;> fin_cases i <;> simp [embed,Background.rotation,CheegerCurvature.center,axisMomentum,flat,time,cross_apply,hD] <;>
    field_simp [hd.ne',hA,hB] <;> grind only

def flatVector {t : ℝ} (ht : 0<t) (p : Petersen.Total) (v : E₄) : Background.Total :=
  (Background.cometricEquiv (Cheeger.ambientPoint p) ht).symm (Cheeger.ambientD p v)

theorem flatVector_center {a c s : ℝ} (ha : 1<a) (hc : c^2+s^2=1) (x : Coords) :
    flatVector (time_pos ha) (center hc) (chartChange hc (vector x)) = embed c s (flat a c x) := by
  rw [flatVector,ambientD_center]
  apply (LinearEquiv.symm_apply_eq _).mpr
  exact (flat_cometric ha hc x).symm

theorem flatVector_orthogonal {t : ℝ} (ht : 0<t) (R : Orthogonal) (p : Petersen.Total) (v : E₄) :
    flatVector ht (totalMap R p) (tangentChange R p v) = ambientTotal R (flatVector ht p v) := by
  simp only [flatVector,ambient_totalMap,ambientD_orthogonal]
  apply (LinearEquiv.symm_apply_eq _).mpr
  rw [Background.cometricEquiv_apply,cometricHalf_orthogonal,← Background.cometricEquiv_apply _ ht,
    LinearEquiv.apply_symm_apply]

/-- Vertical part of the horizontal curvature expression, in Cartesian coordinates. -/
def verticalTerm (t : ℝ) (p x y : Background.Total) : Background.Vec :=
  (2:ℝ) • (x.1 ⨯₃ y.1 + x.2 ⨯₃ y.2) + t • (Background.momentum p x ⨯₃ Background.momentum p y)

def axisPairAt (a : ℝ) (p : Background.Total) (u v : Background.Vec) : ℝ :=
  let c := p.1 ⬝ᵥ p.2
  (u ⬝ᵥ v + axisCorrection a c p.1 p.2 u v/(a*a-c*c))/(a+1)

def ambientNumerator (a : ℝ) (p x y : Background.Total) : ℝ :=
  let t := time a
  let v := verticalTerm t p x y
  (Background.bracketEnergy p x y (t^3/4) + 3*axisPairAt a p v v/4)/2

private theorem vertical_center {a c s : ℝ} (hc : c^2+s^2=1) (x y : Coords) :
    verticalTerm (time a) (CheegerCurvature.center c s) (embed c s x) (embed c s y) = (frameForms a c s x y).vertical := by
  rw [verticalTerm,embed_momentum hc,embed_momentum hc]
  ext k; fin_cases k <;> simp [embed,frameForms,cross3,cross_apply,area] <;> ring

private theorem ambient_center {a c s : ℝ} (hc : c^2+s^2=1) (x y : Coords) :
    ambientNumerator a (CheegerCurvature.center c s) (embed c s x) (embed c s y) =
      pairing a c s (frameForms a c s x y) (frameForms a c s x y) := by
  rw [ambientNumerator,vertical_center hc,CheegerCurvature.bracketEnergy_embed hc]
  have hd (u v : Background.Vec) : u ⬝ᵥ v = dot3 u v := by simp [dot3,Matrix.vec3_dotProduct]
  simp only [pairing,frameForms,CheegerCurvature.frameForms,axisPairAt,axisPair,CheegerCurvature.center,hd]
  simp [dot3]
  ring

theorem ambientNumerator_orthogonal (a : ℝ) (R : Orthogonal) (p x y : Background.Total) :
    ambientNumerator a (ambientTotal R p) (ambientTotal R x) (ambientTotal R y) =
      ambientNumerator a p x y := by
  obtain ⟨d,hd,HC⟩ := oriented_cross R
  let A := ambientMap R
  have hm (v : Background.Total) : Background.momentum (ambientTotal R p) (ambientTotal R v) = d • A (Background.momentum p v) := by
    change A p.1 ⨯₃ A v.1 + A p.2 ⨯₃ A v.2 = d • A (p.1 ⨯₃ v.1+p.2 ⨯₃ v.2)
    rw [A.map_add,smul_add,HC,HC]
  have hcross (v w : Background.Vec) : A v ⨯₃ A w = d • A (v ⨯₃ w) := HC v w
  have hs (v w : Background.Vec) : (d • v) ⨯₃ (d • w) = v ⨯₃ w := by
    simp only [map_smul,LinearMap.smul_apply,smul_smul,hd,one_smul]
  have hf (w : Background.Total) : (ambientTotal R w).1 = A w.1 := rfl
  have hg (w : Background.Total) : (ambientTotal R w).2 = A w.2 := rfl
  have hv : verticalTerm (time a) (ambientTotal R p) (ambientTotal R x) (ambientTotal R y) =
      d • A (verticalTerm (time a) p x y) := by
    simp only [verticalTerm,hm,hf,hg,hs,hcross,A.map_add,A.map_smul,smul_add,
      smul_comm (2:ℝ) d,smul_comm (time a) d]
  have hdot (u v : Background.Vec) : dot3 u v = u ⬝ᵥ v := by simp [dot3,Matrix.vec3_dotProduct]
  have hd' (u v : Background.Vec) : A u ⬝ᵥ A v = u ⬝ᵥ v := ambientMap_dot R u v
  simp only [ambientNumerator,hv,hf,hg,bracketEnergy_orthogonal,axisPairAt,axisCorrection,hdot,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,hd',← mul_assoc,one_mul,mul_mul_mul_comm d _ d _,hd]

/-- The full intrinsic background numerator in an arbitrary tangent plane and
at any positive deformation parameter, expressed in ambient round covectors. -/
theorem intrinsic_eq_ambient {a : ℝ} (ha : 1<a) (p : Petersen.Total) (X Y : E₄) :
    curvatureNumerator (Cheeger.totalMetric (time_pos ha)) p X Y =
      ambientNumerator a (Cheeger.ambientPoint p) (flatVector (time_pos ha) p X) (flatVector (time_pos ha) p Y) := by
  obtain ⟨c,s,h,R,rfl⟩ := standard_center_orbit p
  obtain ⟨X₀,rfl⟩ := (tangentChange R (center h)).surjective X
  obtain ⟨Y₀,rfl⟩ := (tangentChange R (center h)).surjective Y
  obtain ⟨v,rfl⟩ := (chartChange h).surjective X₀
  obtain ⟨w,rfl⟩ := (chartChange h).surjective Y₀
  obtain ⟨x,rfl⟩ := vector_surjective v
  obtain ⟨y,rfl⟩ := vector_surjective w
  rw [ambient_totalMap,flatVector_orthogonal,flatVector_orthogonal,ambientNumerator_orthogonal,
    intrinsic_orthogonal,intrinsic_eq_chart ha h,flatVector_center ha h,flatVector_center ha h,chartNumerator_eq ha h]
  exact (ambient_center h _ _).symm

theorem intrinsic_eq_ambient_time {t : ℝ} (ht : 0<t) (p : Petersen.Total) (X Y : E₄) :
    curvatureNumerator (Cheeger.totalMetric ht) p X Y =
      ambientNumerator (1+t⁻¹) (Cheeger.ambientPoint p) (flatVector ht p X) (flatVector ht p Y) := by
  have ha : 1<1+t⁻¹ := by linarith [inv_pos.mpr ht]
  simpa [time] using intrinsic_eq_ambient ha p X Y

end Petersen.BackgroundTime
