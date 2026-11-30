import Petersen.SchurTaylor

/-! # Parameter derivatives of Schur assembly in a product chart -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Matrix MetricFamily Filter Topology
open scoped Matrix ContDiff

/-- A quadratic matrix polynomial with ordinary Taylor coefficients. -/
def blockPolynomial (a b c : Block) (s : ℝ) : Block := a+s • b+s^2 • c

@[simp] theorem blockPolynomial_zero (a b c : Block) : blockPolynomial a b c 0=a := by
  simp [blockPolynomial]

theorem coeff_blockPolynomial (a b c : Block) (n : Fin 4) :
    coeff (blockPolynomial a b c) n.val = ![a,b,c,0] n := by
  ext i j
  change iteratedDeriv n.val (fun s : ℝ => a i j + s*b i j + s^2*c i j) 0 / (n.val.factorial : ℝ) = _
  have hh := polynomial_coeff (a i j) (b i j) (c i j) 0 n
  simp only [mul_zero,add_zero] at hh
  refine hh.trans ?_
  fin_cases n <;> rfl

private theorem regular_poly (a b c : Block) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun s => blockPolynomial a b c s i j) 0 := by
  simp only [blockPolynomial, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  fun_prop

/-- The difference between a prescribed tensor evaluated on lifted and
unlifted base vectors. -/
def shiftOffset (B C L : Block) := B*Lᵀ+(B*Lᵀ)ᵀ+L*C*Lᵀ

theorem upper_polynomial_coefficients
    (A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂ : Block)
    (hunit : IsUnit C₀.det) (hs : ∀ s, (blockPolynomial C₀ C₁ C₂ s).IsSymm) :
    let L := -(B₀*C₀⁻¹)
    let D₁ := B₁+L*C₁
    let D₂ := B₂+L*C₂
    let F := fun s => Schur.upperBlock (blockPolynomial A₀ A₁ A₂ s)
      (blockPolynomial B₀ B₁ B₂ s) (blockPolynomial C₀ C₁ C₂ s)
    coeff F 1 = A₁-shiftOffset B₁ C₁ L ∧
    coeff F 2 = A₂-shiftOffset B₂ C₂ L + D₁*C₀⁻¹*D₁ᵀ ∧
    coeff F 3 = D₂*C₀⁻¹*D₁ᵀ+D₁*C₀⁻¹*D₂ᵀ-D₁*C₀⁻¹*C₁*C₀⁻¹*D₁ᵀ := by
  let L := -(B₀*C₀⁻¹)
  let D₁ := B₁+L*C₁
  let D₂ := B₂+L*C₂
  let C := blockPolynomial C₀ C₁ C₂
  let B := blockPolynomial B₀ B₁ B₂
  let A := blockPolynomial A₀ A₁ A₂
  let A' := blockPolynomial (A₀-shiftOffset B₀ C₀ L) (A₁-shiftOffset B₁ C₁ L)
    (A₂-shiftOffset B₂ C₂ L)
  let D := blockPolynomial 0 D₁ D₂
  have h₀ : B₀+L*C₀=0 := by simp [L, Matrix.nonsing_inv_mul_cancel_right _ _ hunit]
  have hD (s : ℝ) : D s = B s+L*C s := by
    simp only [D,D₁,D₂,B,C,blockPolynomial,smul_add,Matrix.mul_add,Matrix.mul_smul,zero_add]
    rw [show B₀+s • B₁+s^2 • B₂+(L*C₀+s • (L*C₁)+s^2 • (L*C₂)) =
      B₀+L*C₀+(s • B₁+s • (L*C₁))+(s^2 • B₂+s^2 • (L*C₂)) by abel, h₀,zero_add]
  have hA (s : ℝ) : A' s = A s-shiftOffset (B s) (C s) L := by
    simp only [A',A,B,C,blockPolynomial,shiftOffset,smul_sub,smul_add,Matrix.add_mul,
      Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.transpose_add,Matrix.transpose_smul]
    abel
  have he : (fun s=>Schur.upperBlock (A s) (B s) (C s)) =ᶠ[𝓝 0]
      (fun s=>Schur.upperBlock (A' s) (D s) (C s)) := by
    have hd : ContinuousAt (fun s=>(C s).det) 0 := by
      simp only [Matrix.det_fin_two]
      exact (((regular_poly _ _ _ 0 0).mul (regular_poly _ _ _ 1 1)).sub
        ((regular_poly _ _ _ 0 1).mul (regular_poly _ _ _ 1 0))).continuousAt
    have hzero : (C 0).det ≠ 0 := by simpa [C] using hunit.ne_zero
    filter_upwards [hd.eventually_ne hzero] with s h
    rw [hD,hA,MetricFamily.shift_identity _ _ _ _ (hs s) (isUnit_iff_ne_zero.mpr h)]
    simp only [shiftOffset,Schur.upperBlock]
    abel
  have hE := schur_horizontal_expansion A' D C (regular_poly _ _ _) (regular_poly _ _ _)
    (regular_poly _ _ _) (by simp [D]) (by simpa [C] using hunit)
  dsimp only at hE
  rw [← coeff_congr he 1,← coeff_congr he 2, ← coeff_congr he 3] at hE
  have two (a b c : Block) : coeff (blockPolynomial a b c) 2 = c :=
    coeff_blockPolynomial a b c (2 : Fin 4)
  have one (a b c : Block) : coeff (blockPolynomial a b c) 1 = b :=
    coeff_blockPolynomial a b c (1 : Fin 4)
  have three (a b c : Block) : coeff (blockPolynomial a b c) 3 = 0 :=
    coeff_blockPolynomial a b c (3 : Fin 4)
  simpa only [A',D,C,two,one,three,blockPolynomial_zero,zero_add] using hE

end Petersen.Certificate.BackgroundJets
