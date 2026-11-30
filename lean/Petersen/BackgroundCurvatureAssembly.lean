import Petersen.BackgroundCurvatureComponents

/-! # Curvature assembly for an arbitrary collection of spatial metric jets -/

noncomputable section
namespace Petersen.BackgroundCurvature
set_option synthInstance.maxSize 20000
set_option maxSynthPendingDepth 100
set_option maxHeartbeats 400000
open FlatCoordinates Matrix Certificate Certificate.BackgroundJets
open Certificate.CheegerCurvature (Ix pairs area)
open scoped ContDiff Matrix

abbrev SpatialJets := Coords → Index → Index → Jet₂

def jetD (J : SpatialJets) (i j k : Index) := (J (basisDir k) i j).linear

def jetH (J : SpatialJets) (i j k l : Index) :=
  (J (basisDir k+basisDir l) i j).quadratic - (J (basisDir k) i j).quadratic -
    (J (basisDir l) i j).quadratic

def jetGamma (J : SpatialJets) (i j l : Index) :=
  (jetD J j l i + jetD J i l j - jetD J i j l)/2

def jetRiemann (J : SpatialJets) (C : Index → Index → ℝ) (i j k l : Index) :=
  (jetH J i l j k + jetH J j k i l - jetH J i k j l - jetH J j l i k)/2 +
  ∑ m, ∑ n, C m n*(jetGamma J i l m*jetGamma J j k n - jetGamma J i k m*jetGamma J j l n)

def jetNumerator (J : SpatialJets) (C : Index → Index → ℝ) (x y : Coords) :=
  ∑ i : Ix, ∑ j : Ix, area x y (pairs i).1 (pairs i).2 * area x y (pairs j).1 (pairs j).2 *
    jetRiemann J C (pairs i).1 (pairs i).2 (pairs j).1 (pairs j).2

/-- A field with certified two-jets in every direction and a certified inverse
matrix at the center has the curvature calculated by those spatial jets. -/
theorem curvature_of_jets {J : SpatialJets} {G : E₄ → Bil} (h : ContDiff ℝ ∞ G)
    (hsym : ∀ z a b, G z a b = G z b a)
    (hray : ∀ d i j, HasJet (fun r : ℝ => G (r • vector d) (axis i) (axis j)) (J d i j))
    (C : Index → Index → ℝ)
    (hinv : ∀ i j, (metricMatrix (tensor G) 0)⁻¹ (idx.symm i) (idx.symm j) = C i j)
    (x y : Coords) : coordinateCurvature (tensor G) 0 (vector x) (vector y) = jetNumerator J C x y := by
  have hj (d : Coords) (i j : Index) :
      (J d i j).linear = fderiv ℝ G 0 (vector d) (axis i) (axis j) ∧
      (J d i j).quadratic = fderiv ℝ (fderiv ℝ G) 0 (vector d) (vector d) (axis i) (axis j)/2 := by
    obtain ⟨f,hf,hfjet⟩ := hray d i j
    rw [← hfjet]
    obtain ⟨h₁,h₂⟩ := ray_jets h (vector d) (axis i) (axis j)
    simpa [Jet₂.ofSmooth,hf,iteratedDeriv_one] using And.intro h₁ h₂
  have hD (i j k : Index) : fderiv ℝ G 0 (axis k) (axis i) (axis j) = jetD J i j k := by
    simpa [jetD] using (hj (basisDir k) i j).1.symm
  have hH (i j k l : Index) : fderiv ℝ (fderiv ℝ G) 0 (axis k) (axis l) (axis i) (axis j) = jetH J i j k l := by
    unfold jetH
    rw [(hj _ _ _).2,(hj _ _ _).2,(hj _ _ _).2]
    simp only [vector_add,vector_basis,map_add,ContinuousLinearMap.add_apply]
    rw [(h.contDiffAt (x:=0)).isSymmSndFDerivAt (by simp; decide) (axis l) (axis k)]
    ring
  rw [jet_curvature h hsym,double_wedge_sum]
  unfold jetNumerator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  let M := metricMatrix (tensor G) 0
  have hm : Mᵀ=M := Matrix.ext fun a b => hsym 0 (coordBasis b) (coordBasis a)
  have hΓ (a b l : Index) : connection (fderiv ℝ G 0) (axis a) (axis b) (idx.symm l) = jetGamma J a b l := by
    unfold jetGamma
    change (fderiv ℝ G 0 (axis a) (axis b) (axis l) + fderiv ℝ G 0 (axis b) (axis a) (axis l) -
      fderiv ℝ G 0 (axis l) (axis a) (axis b))/2 = _
    rw [hD,hD,hD]
  have changeIndex (f : FrameIndex → ℝ) : ∑ i, f i = ∑ i, f (idx.symm i) := (idx.symm.sum_comp f).symm
  change alternatingPart (curvatureFour _ _ M⁻¹) _ _ _ _ = _
  rw [alt_eq _ _ _ (by rw [Matrix.transpose_nonsing_inv,hm])]
  simp only [hH,invPair_sum,jetRiemann,mul_sub,Finset.sum_sub_distrib]
  congr 2 <;> rw [changeIndex] <;> apply Finset.sum_congr rfl <;> intro k _ <;>
    rw [changeIndex] <;> apply Finset.sum_congr rfl <;> intro l _ <;> simp only [M,hinv,hΓ]

end Petersen.BackgroundCurvature
