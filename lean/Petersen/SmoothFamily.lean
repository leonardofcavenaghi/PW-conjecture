import Petersen.SmoothFamilyRegularity

/-! # The smooth adapted family

For each choice of smooth corrections, a neighborhood of zero admits smooth
Riemannian metrics with precisely the Schur blocks of Sections 3, 5 and 7.
-/

noncomputable section
namespace Petersen.MetricFamily

open Background Perturbation Matrix Bundle Manifold ContinuousLinearMap Filter
open scoped Matrix ContDiff Topology

local notation "T" => Background.Total
local notation "V₃" => Background.Vec

private def entryForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l r : E →L[ℝ] V₃) (i j : Fin 3) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj i).comp l).smulRight ((ContinuousLinearMap.proj j).comp r)

private def liftBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l r : E →L[ℝ] V₃) (A : Block₃) : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i, ∑ j, A i j • entryForm l r i j

private theorem liftBlock_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l r : E →L[ℝ] V₃) (A : Block₃) (x y : E) :
    liftBlock l r A x y = Schur.pair A (l x) (r y) := by
  simp only [liftBlock, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, entryForm,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Schur.pair, ← Matrix.toBilin'_apply', Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def pairCLM := liftBlock (ContinuousLinearMap.id ℝ V₃) (ContinuousLinearMap.id ℝ V₃)

private theorem pairCLM_apply (A : Block₃) (x y : V₃) : pairCLM A x y = Schur.pair A x y :=
  liftBlock_apply _ _ _ _ _

def blockCLM (A B C : Block₃) : T →L[ℝ] T →L[ℝ] ℝ :=
  liftBlock (fst ℝ V₃ V₃) (fst ℝ V₃ V₃) A +
  liftBlock (fst ℝ V₃ V₃) (snd ℝ V₃ V₃) B +
  liftBlock (snd ℝ V₃ V₃) (fst ℝ V₃ V₃) Bᵀ +
  liftBlock (snd ℝ V₃ V₃) (snd ℝ V₃ V₃) C

theorem blockCLM_apply (A B C : Block₃) (x y : T) :
    blockCLM A B C x y = Schur.blockForm A B C x y := by
  simp only [blockCLM, ContinuousLinearMap.add_apply, liftBlock_apply, Schur.blockForm,
    Schur.pair, dotProduct_transpose_mulVec]
  rfl

section SmoothMatrix

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
local notation "Smooth" => SmoothFn I

private def SM (A : M → Block₃) := ∀ i j, Smooth (fun m => A m i j)

private theorem SM.lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : M → Block₃} (hA : SM (I := I) A) (l r : F →L[ℝ] V₃) : Smooth (fun m => liftBlock l r (A m)) := by
  apply contMDiff_finsetSum
  intro i _
  apply contMDiff_finsetSum
  intro j _
  exact (hA i j).smul contMDiff_const

/-- Pointwise variant of entrywise smoothness for an inverse.
Only the matrix at the point under consideration needs to be invertible. -/
private theorem inv_entries_at {A : M → Block₃} (hA : SM (I := I) A) {x : M}
    (hn : (A x).det ≠ 0) (i j : Fin 3) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun m => (A m)⁻¹ i j) x := by
  have hd : Smooth (fun m => (A m).det) := by
    simp only [Matrix.det_fin_three]
    repeat' first | apply ContMDiff.add | apply ContMDiff.sub | apply ContMDiff.mul
                  | apply ContMDiff.neg | exact hA _ _
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two, Matrix.submatrix_apply]
  apply ((hd x).inv₀ hn).mul
  exact contMDiffAt_const.mul (((hA _ _ x).mul (hA _ _ x)).sub ((hA _ _ x).mul (hA _ _ x)))

private def SMAt (A : M → Block₃) (x : M) :=
  ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun m => A m i j) x

private theorem SMAt.mul {A B : M → Block₃} {x : M} (hA : SMAt (I := I) A x) (hB : SMAt (I := I) B x) :
    SMAt (I := I) (fun m => A m * B m) x := by
  intro i j
  simp only [Matrix.mul_apply]
  apply contMDiffAt_finsetSum
  exact fun k _ => (hA i k).mul (hB k j)

private theorem SMAt.lift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : M → Block₃} {x : M} (hA : SMAt (I := I) A x) (l r : F →L[ℝ] V₃) :
    ContMDiffAt I 𝓘(ℝ,F →L[ℝ] F →L[ℝ] ℝ) ∞ (fun m => liftBlock l r (A m)) x := by
  apply contMDiffAt_finsetSum
  intro i _
  apply contMDiffAt_finsetSum
  exact fun j _ => (hA i j).smul contMDiffAt_const

/-- Pointwise joint smoothness of Cartesian Schur assembly for arbitrary
smooth base, mixed, and vertical block matrices. -/
theorem schurForm_smoothAt {A B C : M → Block₃} (hA : ∀ i j, Smooth (fun m => A m i j))
    (hB : ∀ i j, Smooth (fun m => B m i j)) (hC : ∀ i j, Smooth (fun m => C m i j))
    (x : M) (hd : (C x).det ≠ 0) :
    ContMDiffAt I 𝓘(ℝ,T →L[ℝ] T →L[ℝ] ℝ) ∞
      (fun m => blockCLM (Schur.upperBlock (A m) (B m) (C m)) (B m) (C m)) x := by
  have hB' : SMAt (I := I) B x := fun i j => hB i j x
  have hC' : SMAt (I := I) C x := fun i j => hC i j x
  have hBT : SMAt (I := I) (fun m => (B m)ᵀ) x := fun i j => hB j i x
  have hInv : SMAt (I := I) (fun m => (C m)⁻¹) x := inv_entries_at hC hd
  have hU : SMAt (I := I) (fun m => Schur.upperBlock (A m) (B m) (C m)) x :=
    fun i j => (hA i j x).add ((hB'.mul hInv).mul hBT i j)
  exact (((hU.lift _ _).add (hB'.lift _ _)).add (hBT.lift _ _)).add (hC'.lift _ _)

end SmoothMatrix

variable {t : ℝ} (ht : 0 < t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues) (s : ℝ)

/-- Auxiliary vertical positivity, guaranteed uniformly for all small `s`. -/
def FamilyPositive := ∀ p, Schur.StrictlyPositive (vertMatrix ht a f s p)

def fullForm (p : Petersen.Total) : T →L[ℝ] T →L[ℝ] ℝ :=
  let B := mixedMatrix ht a f s p
  let C := vertMatrix ht a f s p
  blockCLM (Schur.upperBlock (baseMatrix t a.c s p.1) B C) B C

/-- Joint smoothness in the perturbation parameter and the sphere points at every
point where the vertical block has nonzero determinant. -/
theorem fullForm_smoothAt {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    (hf : SmoothCorrections f) {S : M → ℝ} {P : M → Petersen.Total}
    (hS : SmoothFn I S) (hP : ContMDiff I totalModel ∞ P) (x : M)
    (hdet : (vertMatrix ht a f (S x) (P x)).det ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, T →L[ℝ] T →L[ℝ] ℝ) ∞ (fun m => fullForm ht a f (S m) (P m)) x := by
  let A := fun m => baseMatrix t a.c (S m) (P m).1
  let B := fun m => mixedMatrix ht a f (S m) (P m)
  let C := fun m => vertMatrix ht a f (S m) (P m)
  have hA : SM (I := I) A := by
    intro i j
    simp only [A, baseMatrix, LinearMap.BilinForm.toMatrix'_apply, baseTensor_apply]
    exact smooth_base_param _ _ hS (Cheeger.point_smooth.comp (contMDiff_fst.comp hP))
      contMDiff_const contMDiff_const
  have hB : SM (I := I) B := smooth_mixed_entries ht a hf hP hS
  have hC : SM (I := I) C := smooth_vert_entries ht a hf hP hS
  exact schurForm_smoothAt hA hB hC x hdet

private theorem fullForm_smooth (hf : SmoothCorrections f) (hpos : FamilyPositive ht a f s) :
    SmoothFn totalModel (fullForm ht a f s) :=
  fun p => fullForm_smoothAt ht a f hf contMDiff_const contMDiff_id p (hpos p).isUnit_det.ne_zero

private def totalPairCLM (p : Petersen.Total) : E₄ →L[ℝ] E₄ →L[ℝ] ℝ :=
  pullbackPair (E := E₄) (fullForm ht a f s p) (Cheeger.ambientD p)

private theorem totalPairCLM_pos (hpos : FamilyPositive ht a f s) (p : Petersen.Total)
    (x : TangentSpace totalModel p) (hx : x ≠ 0) : 0 < totalPairCLM ht a f s p x x := by
  change 0 < blockCLM _ _ _ _ _
  rw [blockCLM_apply]
  exact Schur.positive _ _ _ (baseMatrix_positive ht a s p.1) (vertMatrix_symm ht a f s p) (hpos p)
    _ (fun he => hx (Cheeger.ambientD_injective p (he.trans (Cheeger.ambientD p).map_zero.symm)))

def smoothTotal (hf : SmoothCorrections f) (hpos : FamilyPositive ht a f s) : TotalMetric where
  inner := totalPairCLM ht a f s
  symm p x y := by
    change blockCLM _ _ _ _ _ = blockCLM _ _ _ _ _
    rw [blockCLM_apply, blockCLM_apply]
    exact Schur.symmetric _ _ _ (baseMatrix_symm t a.c s p.1) (vertMatrix_symm ht a f s p)
      (hpos p).isUnit_det _ _
  pos := totalPairCLM_pos ht a f s hpos
  isVonNBounded p := bounded_unit_quad (E := E₄) _ (totalPairCLM_pos ht a f s hpos p)
  contMDiff := by
    simpa only [totalPairCLM, ← Cheeger.ambientD_eq] using
      contMDiff_pullback_pair Cheeger.ambientPoint_smooth (fullForm_smooth ht a f s hf hpos)

private def basePairCLM (p : Sphere₂) : E₂ →L[ℝ] E₂ →L[ℝ] ℝ :=
  pullbackPair (E := E₂) (pairCLM (baseMatrix t a.c s p)) (Cheeger.sphereDifferential p)

include ht in
private theorem basePairCLM_pos (p : Sphere₂) (x : TangentSpace (𝓡 2) p) (hx : x ≠ 0) :
    0 < basePairCLM (t := t) a s p x x := by
  change 0 < pairCLM _ _ _
  rw [pairCLM_apply]
  exact baseMatrix_positive ht a s p _ fun he =>
    hx (Cheeger.sphereDifferential_injective p (he.trans (Cheeger.sphereDifferential p).map_zero.symm))

include ht in
def smoothBase : BaseMetric where
  inner := basePairCLM (t := t) a s
  symm p x y := by
    change pairCLM _ _ _ = pairCLM _ _ _
    simp only [pairCLM_apply, Schur.pair]
    simpa only [(baseMatrix_symm t a.c s p).eq] using
      Matrix.dotProduct_transpose_mulVec (baseMatrix t a.c s p) (Cheeger.sphereDifferential p x) (Cheeger.sphereDifferential p y)
  pos := basePairCLM_pos ht a s
  isVonNBounded p := bounded_unit_quad (E := E₂) _ (basePairCLM_pos ht a s p)
  contMDiff := by
    have hA : SM (I := 𝓡 2) (baseMatrix t a.c s) := smooth_base_entries t a.c s
    simpa only [basePairCLM, ← Cheeger.sphereDifferential_eq] using
      contMDiff_pullback_pair Cheeger.point_smooth (hA.lift (ContinuousLinearMap.id ℝ V₃) (ContinuousLinearMap.id ℝ V₃))

variable (hf : SmoothCorrections f) (hpos : FamilyPositive ht a f s)

theorem smoothTotal_inner (p : Petersen.Total) (X Y : TangentSpace totalModel p) :
    (smoothTotal ht a f s hf hpos).inner p X Y =
      Schur.blockForm (Schur.upperBlock (baseMatrix t a.c s p.1) (mixedMatrix ht a f s p)
        (vertMatrix ht a f s p)) (mixedMatrix ht a f s p) (vertMatrix ht a f s p)
        (Cheeger.ambientD p X) (Cheeger.ambientD p Y) := blockCLM_apply _ _ _ _ _

theorem smoothBase_inner (p : Sphere₂) (x y : TangentSpace (𝓡 2) p) :
    (smoothBase ht a s).inner p x y = base (Cheeger.point p) t a.c s
      (Cheeger.sphereDifferential p x) (Cheeger.sphereDifferential p y) := by
  change pairCLM _ _ _ = _
  rw [pairCLM_apply, baseMatrix, Schur.pair, ← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix', baseTensor_apply]
  rfl

theorem smooth_projection : ProjectionSubmersion (smoothTotal ht a f s hf hpos) (smoothBase ht a s) := by
  intro p
  refine ⟨projDifferential_surjective p, ?_⟩
  let B := mixedMatrix ht a f s p
  let C := vertMatrix ht a f s p
  let A := baseMatrix t a.c s p.1
  have hC := hpos p
  have hor (X : TangentSpace totalModel p) (hX : Horizontal (smoothTotal ht a f s hf hpos) p X) :
      Cheeger.ambientD p X = Schur.horizontalLift B C (Cheeger.ambientD p X).1 := by
    let Z := Cheeger.ambientD p X
    let w := Z.2 + Schur.correction B C Z.1
    have hw : Cheeger.point p.2 ⬝ᵥ w = 0 := by
      rw [show w = Z.2 + Schur.correction B C Z.1 from rfl, dotProduct_add,
        correction_tangent ht a f s p hC Z.1, add_zero]
      exact (Cheeger.ambientD_tangent p X).2
    obtain ⟨u, hu⟩ := (Cheeger.mem_range_sphereDifferential p.2 w).mpr hw
    have hz := hX (0,u) (projDifferential_apply p _)
    rw [smoothTotal_inner, show Cheeger.ambientD p (0,u) = (0,w) from
      Prod.ext (Cheeger.sphereDifferential p.1).map_zero hu,
      Schur.complete_square _ _ _ (vertMatrix_symm ht a f s p) hC.isUnit_det] at hz
    have hw' : Schur.pair C w w = 0 := by simpa [Schur.correction, Schur.pair, w, Z, B, C] using hz
    have hw0 : w = 0 := by
      by_contra h
      exact (hC w h).ne' hw'
    exact Prod.ext rfl (eq_neg_of_add_eq_zero_left hw0)
  intro X Y hx hy
  rw [smoothTotal_inner, hor X hx, hor Y hy, Schur.horizontal_isometry _ _ _
    (vertMatrix_symm ht a f s p) hC.isUnit_det, smoothBase_inner,
    projDifferential_apply, projDifferential_apply, baseMatrix_pair]
  rfl

theorem smooth_mixed (p : Petersen.Total) (x : TangentSpace (𝓡 2) p.1)
    (y : TangentSpace (𝓡 2) p.2) :
    (smoothTotal ht a f s hf hpos).inner p (x,0) (0,y) = prescribed ht a f s p (x,0) (0,y) := by
  let v := Cheeger.sphereDifferential p.1 x
  let w := Cheeger.sphereDifferential p.2 y
  have he : tangentProjection (Cheeger.point p.2) w = w := by
    simp only [tangentProjection_apply, (Cheeger.mem_range_sphereDifferential p.2 w).mp ⟨y,rfl⟩,
      zero_smul, sub_zero]
  have hx : Cheeger.ambientD p (x,0) = (v,0) := Prod.ext rfl (Cheeger.sphereDifferential p.2).map_zero
  have hy : Cheeger.ambientD p (0,y) = (0,w) := Prod.ext (Cheeger.sphereDifferential p.1).map_zero rfl
  rw [smoothTotal_inner, hx, hy, Schur.blockForm]
  simp only [Schur.pair, Matrix.mulVec_zero, zero_dotProduct, dotProduct_zero, zero_add, add_zero]
  change Schur.pair (mixedMatrix ht a f s p) v w = _
  rw [mixedMatrix_pair, he, prescribedTensor_apply, prescribed, Cheeger.totalPair, hx, hy]

theorem smooth_vertical (p : Petersen.Total) (x y : TangentSpace (𝓡 2) p.2) :
    (smoothTotal ht a f s hf hpos).inner p (0,x) (0,y) = prescribed ht a f s p (0,x) (0,y) := by
  let v := Cheeger.sphereDifferential p.2 x
  let w := Cheeger.sphereDifferential p.2 y
  have hv := (Cheeger.mem_range_sphereDifferential p.2 v).mp ⟨x,rfl⟩
  have hw := (Cheeger.mem_range_sphereDifferential p.2 w).mp ⟨y,rfl⟩
  have hx : Cheeger.ambientD p (0,x) = (0,v) := Prod.ext (Cheeger.sphereDifferential p.1).map_zero rfl
  have hy : Cheeger.ambientD p (0,y) = (0,w) := Prod.ext (Cheeger.sphereDifferential p.1).map_zero rfl
  rw [smoothTotal_inner, hx, hy, Schur.blockForm]
  simp only [Schur.pair, zero_dotProduct, zero_add]
  change Schur.pair (vertMatrix ht a f s p) v w = _
  rw [vertMatrix_pair, tangentProjection_apply, tangentProjection_apply, hv, hw]
  simp only [zero_smul, sub_zero, zero_mul, add_zero]
  rw [prescribedTensor_apply, prescribed, Cheeger.totalPair, hx, hy]

theorem smoothTotal_assembled (p : Petersen.Total) (X Y : TangentSpace totalModel p) :
    (smoothTotal ht a f s hf hpos).inner p X Y = assembled ht a f s p X Y :=
  schur_of_submersion _ _ (smooth_projection ht a f s hf hpos) p _ _ _
    (fun i j => smoothBase_inner ht a s p.1 (sphereFrame i) (sphereFrame j)) (fun i j => smooth_mixed ht a f s hf hpos p (sphereFrame i) (sphereFrame j))
    (fun i j => smooth_vertical ht a f s hf hpos p (sphereFrame i) (sphereFrame j)) X Y

/-- The family starts at the given Cheeger metric. -/
theorem assembled_zero (p : Petersen.Total) (X Y : TangentSpace totalModel p) :
    assembled ht a f 0 p X Y = (Cheeger.totalMetric ht).inner p X Y := by
  symm
  apply schur_of_submersion _ _ (Cheeger.background_projection ht)
  · intro i j
    simp [baseBlock, Cheeger.baseMetric_inner, Cheeger.basePair, base, baseRound, frame]
  · intro i j
    exact (Cheeger.totalMetric_inner ht p _ _).trans (prescribed_zero ht a f p _ _).symm
  · intro i j
    exact (Cheeger.totalMetric_inner ht p _ _).trans (prescribed_zero ht a f p _ _).symm

include hf in
/-- A uniform interval of genuine smooth metrics realizes the assembled
family and its prescribed base metric as Riemannian submersions. -/
theorem eventually_realized :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ (g : TotalMetric) (b : BaseMetric), ProjectionSubmersion g b ∧
      (∀ p X Y, g.inner p X Y = assembled ht a f s p X Y) ∧
      (∀ p X Y, b.inner p X Y = base (Cheeger.point p) t a.c s
        (Cheeger.sphereDifferential p X) (Cheeger.sphereDifferential p Y)) := by
  filter_upwards [eventually_vert_positive ht a hf] with s hs
  exact ⟨_, _, smooth_projection ht a f s hf hs, smoothTotal_assembled ht a f s hf hs,
    smoothBase_inner ht a s⟩

end Petersen.MetricFamily
