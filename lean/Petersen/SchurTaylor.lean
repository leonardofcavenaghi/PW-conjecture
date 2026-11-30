import Petersen.SmoothFamily
import Petersen.CertificateJets

/-! # Taylor expanding the horizontal block of the actual assembled family

We evaluate the metric on a fixed frame for the *background* horizontal
distribution. The vertical and mixed blocks vary with the parameter. The
coefficients below are factorial-normalized derivatives of real functions.
-/

noncomputable section
namespace Petersen.MetricFamily

open Matrix Filter Set Certificate
open scoped Matrix Topology ContDiff Manifold

/-- Normalized Taylor coefficient of each entry of a matrix family. -/
def coeff (A : ℝ → Block) (n : ℕ) : Block :=
  Matrix.of fun i j => iteratedDeriv n (fun s => A s i j) 0 / n.factorial

private def regular (A : ℝ → Block) : Prop :=
  ∀ i j, ContDiffAt ℝ ∞ (fun s => A s i j) 0

private theorem regular.mul {A B : ℝ → Block} (hA : regular A) (hB : regular B) :
    regular (fun s => A s * B s) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

private theorem regular.add {A B : ℝ → Block} (hA : regular A) (hB : regular B) :
    regular (fun s => A s + B s) := fun i j => (hA i j).add (hB i j)

private theorem regular.trans {A : ℝ → Block} (hA : regular A) :
    regular (fun s => (A s)ᵀ) := fun i j => hA j i

private theorem regular.inv {A : ℝ → Block} (hA : regular A) (hn : (A 0).det ≠ 0) :
    regular (fun s => (A s)⁻¹) := by
  intro i j
  have hd : ContDiffAt ℝ ∞ (fun s => (A s).det) 0 := by
    simp only [Matrix.det_fin_two]
    exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_one, Matrix.submatrix_apply]
  exact (hd.inv hn).mul (contDiffAt_const.mul (hA _ _))

private def germs (A : ℝ → Block) (hA : regular A) : Matrix (Fin 2) (Fin 2) smoothAtZero :=
  Matrix.of fun i j => ⟨fun s => A s i j, hA i j⟩

private theorem coeff_germs (A : ℝ → Block) (hA : regular A) (n : ℕ) :
    coeff A n = matrixCoeff n (taylor.mapMatrix (germs A hA)) := by
  ext i j
  exact (taylor_coeff ((germs A hA) i j) n).symm

private theorem coeff_mul (A B : ℝ → Block) (hA : regular A) (hB : regular B) (n : ℕ) :
    coeff (fun s => A s * B s) n = Schur.coeffMul (coeff A) (coeff B) n := by
  have he : germs (fun s => A s * B s) (hA.mul hB) = germs A hA * germs B hB := by
    ext i j s
    simp [germs, Matrix.mul_apply, Fin.sum_univ_two]
  rw [coeff_germs _ (hA.mul hB), he, map_mul, matrixCoeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold Schur.coeffMul
  simp only [coeff_germs _ hA, coeff_germs _ hB]

private theorem coeff_add (A B : ℝ → Block) (hA : regular A) (hB : regular B) (n : ℕ) :
    coeff (fun s => A s + B s) n = coeff A n + coeff B n := by
  ext i j
  simp only [coeff, Matrix.of_apply, Matrix.add_apply]
  have he : (fun s => A s i j + B s i j) = (fun s => A s i j) + (fun s => B s i j) := rfl
  rw [he, iteratedDeriv_add ((hA i j).of_le (by exact_mod_cast le_top))
    ((hB i j).of_le (by exact_mod_cast le_top)), add_div]

theorem coeff_congr {A B : ℝ → Block} (h : A =ᶠ[𝓝 0] B) (n : ℕ) :
    coeff A n = coeff B n := by
  ext i j
  change iteratedDeriv n _ 0 / (n.factorial : ℝ) = iteratedDeriv n _ 0 / _
  apply congrArg (· / (n.factorial : ℝ))
  apply Filter.EventuallyEq.iteratedDeriv_eq
  exact h.mono fun s hs => congrArg (fun M : Block => M i j) hs

@[simp] theorem coeff_zero (A : ℝ → Block) : coeff A 0 = A 0 := by
  ext i j
  simp [coeff]

private theorem coeff_horizontal (A D C : ℝ → Block) (hA : regular A) (hD : regular D)
    (hC : regular C) (hc : IsUnit (C 0).det) (n : ℕ) :
    coeff (fun s => Schur.upperBlock (A s) (D s) (C s)) n =
      Schur.horizontalCoeff (coeff A) (coeff D) (coeff fun s => (C s)⁻¹) n := by
  have he := hC.inv hc.ne_zero
  unfold Schur.upperBlock Schur.horizontalCoeff
  rw [coeff_add A _ hA ((hD.mul he).mul hD.trans), coeff_mul _ _ (hD.mul he) hD.trans]
  have h₁ : coeff (fun s => D s * (C s)⁻¹) = Schur.coeffMul (coeff D) (coeff fun s => (C s)⁻¹) :=
    funext (coeff_mul _ _ hD he)
  rw [h₁]
  rfl

theorem shift_identity (base B C K : Block) (hs : C.IsSymm) (hc : IsUnit C.det) :
    Schur.upperBlock base (B + K*C) C =
      Schur.upperBlock base B C + B*Kᵀ + (B*Kᵀ)ᵀ + K*C*Kᵀ := by
  simp only [Schur.upperBlock, Matrix.transpose_add, Matrix.transpose_mul, hs.eq,
    Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    C.nonsing_inv_mul_cancel_left _ hc, C.mul_nonsing_inv_cancel_left _ hc]
  abel

/-- The background horizontal frame has vertical coordinates given by
the rows of this matrix. -/
def backgroundShift {t : ℝ} (ht : 0 < t) (a : Perturbation.Amplitudes)
    (f : Petersen.Total → Perturbation.CorrectionValues) (p : Petersen.Total) : Block :=
  -(mixedBlock ht a f 0 p * (verticalBlock ht a f 0 p)⁻¹)

def graphFrame (K : Block) (i : Fin 2) : E₄ := (sphereFrame i, WithLp.toLp 2 (K i))

private theorem horizontal_restriction (base B C K : Block) (hs : C.IsSymm) (hc : IsUnit C.det)
    (i j : Fin 2) :
    Schur.blockForm (Schur.upperBlock base B C) B C
      (splitComponents (graphFrame K i)) (splitComponents (graphFrame K j)) =
      Schur.upperBlock base (B+K*C) C i j := by
  have he (k : Fin 2) : components (sphereFrame k) = Pi.single k 1 := by
    ext a
    simp [components, sphereFrame, EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
  change Schur.pair (Schur.upperBlock base B C) (components (sphereFrame i)) (components (sphereFrame j)) +
    Schur.pair B (components (sphereFrame i)) (K j) + Schur.pair B (components (sphereFrame j)) (K i) +
    Schur.pair C (K i) (K j) = _
  rw [he, he, shift_identity _ _ _ _ hs hc]
  simp [Schur.pair, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply,
    Matrix.transpose_apply]
  all_goals fin_cases i <;> fin_cases j <;> simp <;> ring

variable {t : ℝ} (ht : 0 < t) (a : Perturbation.Amplitudes)
    (f : Petersen.Total → Perturbation.CorrectionValues) (p : Petersen.Total)

/-- Vertical block of the background metric in model tangent coordinates. -/
theorem vertical_zero_positive : Schur.StrictlyPositive (verticalBlock ht a f 0 p) := by
  let g : E₄ →L[ℝ] E₄ →L[ℝ] ℝ := (Cheeger.totalMetric ht).inner p
  let j := ContinuousLinearMap.inr ℝ E₂ E₂
  have he : verticalBlock ht a f 0 p = frameMatrix (g.bilinearComp j j) := by
    ext i k
    exact (prescribed_zero ht a f p _ _).trans (Cheeger.totalMetric_inner ht p _ _).symm
  rw [he]
  intro x hx
  let v := WithLp.toLp 2 x
  change 0 < Schur.pair _ (components v) (components v)
  rw [frameMatrix_pair]
  apply (Cheeger.totalMetric ht).pos p (0,v)
  intro he
  exact hx (congrArg (fun u : E₄ => components u.2) he)

/-- The metric measured on the fixed background horizontal frame. -/
def horizontalBlock (s : ℝ) : Block :=
  let e := graphFrame (backgroundShift ht a f p)
  Matrix.of fun i j => assembled ht a f s p (e i) (e j)

/-- The mixed block after passage to background horizontal coordinates. -/
def adaptedMixedBlock (s : ℝ) : Block :=
  mixedBlock ht a f s p + backgroundShift ht a f p * verticalBlock ht a f s p

theorem adaptedMixed_zero : adaptedMixedBlock ht a f p 0 = 0 := by
  let hc := (vertical_zero_positive ht a f p).isUnit_det
  simp only [adaptedMixedBlock, backgroundShift, Matrix.neg_mul,
    Matrix.nonsing_inv_mul_cancel_right _ _ hc, add_neg_cancel]

/-- The adapted mixed block really is the mixed restriction of the prescribed
polynomial to one fixed horizontal lift and one vertical sphere vector. -/
theorem adaptedMixed_entry (s : ℝ) (i j : Fin 2) :
    adaptedMixedBlock ht a f p s i j =
      prescribed ht a f s p (graphFrame (backgroundShift ht a f p) i) (0, sphereFrame j) := by
  let K := backgroundShift ht a f p
  let G := pullbackPair (E := E₄) (prescribedTensor ht a f s p).toContinuousBilinearMap
    (Cheeger.ambientD p)
  have hG (X Y : E₄) : G X Y = prescribed ht a f s p X Y := by
    exact prescribedTensor_apply ht a f s p _ _
  let inc := ContinuousLinearMap.inr ℝ E₂ E₂
  have hC : verticalBlock ht a f s p = frameMatrix (G.bilinearComp inc inc) := by
    ext k l
    exact (hG (0,sphereFrame k) (0,sphereFrame l)).symm
  let v := WithLp.toLp 2 (K i)
  have hcv : Schur.pair (verticalBlock ht a f s p) (components v) (components (sphereFrame j)) =
      G (0,v) (0,sphereFrame j) := by
    rw [hC, frameMatrix_pair]
    rfl
  have he : components (sphereFrame j) = Pi.single j 1 := by
    ext k
    simp [components, sphereFrame, EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
  rw [he] at hcv
  change K i ⬝ᵥ (verticalBlock ht a f s p) *ᵥ Pi.single j 1 = _ at hcv
  simp only [Matrix.mulVec_single_one] at hcv
  have hgraph : graphFrame K i = (sphereFrame i,0) + (0,v) := by simp [graphFrame, v]
  rw [← hG, ← show K = backgroundShift ht a f p from rfl, hgraph, map_add, ContinuousLinearMap.add_apply]
  change mixedBlock ht a f s p i j + (K * verticalBlock ht a f s p) i j = _
  rw [hG (sphereFrame i, 0), ← hcv]
  rfl

/-- Each vector of this fixed frame is horizontal for the initial Cheeger metric. -/
theorem graphFrame_horizontal (i : Fin 2) :
    Horizontal (Cheeger.totalMetric ht) p (graphFrame (backgroundShift ht a f p) i) := by
  intro Y hY
  have hy : Y.1 = 0 := (projDifferential_apply p Y).symm.trans hY
  rw [← assembled_zero ht a f]
  let B := mixedBlock ht a f 0 p
  let C := verticalBlock ht a f 0 p
  let e : Components := Pi.single i 1
  have hc := (vertical_zero_positive ht a f p).isUnit_det
  have hsym : C.IsSymm := vertical_symmetric ht a f 0 p
  have he : splitComponents (graphFrame (backgroundShift ht a f p) i) = Schur.horizontalLift B C e := by
    apply Prod.ext
    · ext k
      simp [splitComponents, graphFrame, components, sphereFrame, e,
        EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply, Schur.horizontalLift]
    · change -(B * C⁻¹) i = -(C⁻¹ *ᵥ Bᵀ *ᵥ e)
      congr 1
      ext k
      simp [e, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
      have hs : C⁻¹ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym.eq]
      have hentry (l : Fin 2) : C⁻¹ l k = C⁻¹ k l := congrArg (fun M : Block => M k l) hs
      rw [hentry 0, hentry 1]
      ring
  have hh := Schur.horizontal_vertical (baseBlock t a 0 p.1) B C hsym hc e (components Y.2)
  unfold assembled
  rw [he, show splitComponents Y = (0, components Y.2) from
    Prod.ext (by change components Y.1 = 0; rw [hy]; rfl) rfl]
  exact hh

/-- Equations (6)–(8) in any fixed two-dimensional background horizontal
and vertical frames. The blocks may depend nonpolynomially on the parameter. -/
theorem schur_horizontal_expansion (A D C : ℝ → Block)
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun s => A s i j) 0)
    (hD : ∀ i j, ContDiffAt ℝ ∞ (fun s => D s i j) 0)
    (hC : ∀ i j, ContDiffAt ℝ ∞ (fun s => C s i j) 0)
    (hD₀ : D 0 = 0) (hc : IsUnit (C 0).det) :
    let H := fun s => Schur.upperBlock (A s) (D s) (C s)
    coeff H 1 = coeff A 1 ∧
    coeff H 2 = coeff A 2 + coeff D 1 * (C 0)⁻¹ * (coeff D 1)ᵀ ∧
    coeff H 3 = coeff A 3 + coeff D 2 * (C 0)⁻¹ * (coeff D 1)ᵀ +
      coeff D 1 * (C 0)⁻¹ * (coeff D 2)ᵀ -
      coeff D 1 * (C 0)⁻¹ * coeff C 1 * (C 0)⁻¹ * (coeff D 1)ᵀ := by
  let E := fun s => (C s)⁻¹
  have hr : regular C := hC
  have hd : ContDiffAt ℝ ∞ (fun s => (C s).det) 0 := by
    simp only [Matrix.det_fin_two]
    exact ((hC 0 0).mul (hC 1 1)).sub ((hC 0 1).mul (hC 1 0))
  have hCE : (fun s => C s * E s) =ᶠ[𝓝 0] (fun _ => 1) :=
    (hd.continuousAt.eventually_ne hc.ne_zero).mono fun s hs => (C s).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hs)
  have h₀ : Schur.coeffMul (coeff C) (coeff E) 0 = 1 := by
    rw [← coeff_mul C E hr (hr.inv hc.ne_zero), coeff_congr hCE, coeff_zero]
  have h₁ : Schur.coeffMul (coeff C) (coeff E) 1 = 0 := by
    rw [← coeff_mul C E hr (hr.inv hc.ne_zero), coeff_congr hCE]
    ext i j
    simp [coeff, iteratedDeriv_const]
  have he := Schur.horizontal_coefficients (coeff A) (coeff D) (coeff C) (coeff E)
    (by rwa [coeff_zero]) (by rwa [coeff_zero]) h₀ h₁
  simpa only [coeff_horizontal A D C hA hD hC hc,coeff_zero] using he

/-- Equations (6)–(8) for the metric produced by the nonlinear submersion
constraint. All entries of H, D, C and the base metric on the right are
evaluated on the same fixed frame throughout the parameter variation. -/
theorem assembled_horizontal_coefficients :
    let H := horizontalBlock ht a f p
    let D := adaptedMixedBlock ht a f p
    let C := fun s => verticalBlock ht a f s p
    let A := fun s => baseBlock t a s p.1
    coeff H 1 = coeff A 1 ∧
    coeff H 2 = coeff A 2 + coeff D 1 * (C 0)⁻¹ * (coeff D 1)ᵀ ∧
    coeff H 3 = coeff A 3 + coeff D 2 * (C 0)⁻¹ * (coeff D 1)ᵀ +
      coeff D 1 * (C 0)⁻¹ * (coeff D 2)ᵀ -
      coeff D 1 * (C 0)⁻¹ * coeff C 1 * (C 0)⁻¹ * (coeff D 1)ᵀ := by
  let H := horizontalBlock ht a f p
  let D := adaptedMixedBlock ht a f p
  let C := fun s => verticalBlock ht a f s p
  let A := fun s => baseBlock t a s p.1
  have hA : regular A := by
    intro i j
    dsimp [A, baseBlock, Perturbation.base, Perturbation.baseRound]
    fun_prop
  have hC : regular C := by
    intro i j
    dsimp [C, verticalBlock, prescribed]
    fun_prop
  have hD : regular D := by
    intro i j
    simp only [D, adaptedMixedBlock, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      mixedBlock, verticalBlock, Matrix.of_apply, prescribed]
    fun_prop
  have hc : IsUnit (C 0).det := (vertical_zero_positive ht a f p).isUnit_det
  have hdet : ∀ᶠ s in 𝓝 (0 : ℝ), (C s).det ≠ 0 := by
    have h : ContDiffAt ℝ ∞ (fun s => (C s).det) 0 := by
      simp only [Matrix.det_fin_two]
      exact ((hC 0 0).mul (hC 1 1)).sub ((hC 0 1).mul (hC 1 0))
    exact h.continuousAt.eventually_ne hc.ne_zero
  have hH : H =ᶠ[𝓝 0] (fun s => Schur.upperBlock (A s) (D s) (C s)) := by
    filter_upwards [hdet] with s hs
    apply Matrix.ext
    intro i j
    exact horizontal_restriction _ _ _ _ (vertical_symmetric ht a f s p) (isUnit_iff_ne_zero.mpr hs) i j
  have he := schur_horizontal_expansion A D C hA hD hC (adaptedMixed_zero ht a f p) hc
  dsimp only at he
  rw [← coeff_congr hH 1, ← coeff_congr hH 2, ← coeff_congr hH 3] at he
  exact he

theorem polynomial_coeff (a b c d : ℝ) (n : Fin 4) :
    iteratedDeriv n.val (fun s => a + s*b + s^2*c + s^3*d) 0 / n.val.factorial =
      ![a,b,c,d] n := by
  simp (disch := fun_prop) only [iteratedDeriv_fun_add, iteratedDeriv_mul_const_field,
    iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_id_zero, iteratedDeriv_const]
  fin_cases n <;> norm_num [Nat.factorial]

/-- The first three mixed coefficients on the right hand side of (6)–(8)
are the prescribed tensors evaluated in the fixed horizontal–vertical frame. -/
theorem adaptedMixed_coeff (i j : Fin 2) (n : Fin 4) :
    let x := graphFrame (backgroundShift ht a f p) i
    let y : E₄ := (0,sphereFrame j)
    let X := Cheeger.ambientD p x
    let Y := Cheeger.ambientD p y
    let P := Cheeger.ambientPoint p
    coeff (adaptedMixedBlock ht a f p) n.val i j =
      ![Cheeger.totalPair ht p x y, Perturbation.first P ht a X Y,
        Perturbation.second P ht a (f p) X Y, Perturbation.third P ht (f p) X Y] n := by
  simp only [coeff, Matrix.of_apply, adaptedMixed_entry, prescribed]
  exact polynomial_coeff _ _ _ _ n

theorem vertical_coeff (i j : Fin 2) (n : Fin 4) :
    let x : E₄ := (0, sphereFrame i)
    let y : E₄ := (0, sphereFrame j)
    let X := Cheeger.ambientD p x
    let Y := Cheeger.ambientD p y
    let P := Cheeger.ambientPoint p
    coeff (fun s => verticalBlock ht a f s p) n.val i j =
      ![Cheeger.totalPair ht p x y, Perturbation.first P ht a X Y,
        Perturbation.second P ht a (f p) X Y, Perturbation.third P ht (f p) X Y] n :=
  polynomial_coeff _ _ _ _ n

end Petersen.MetricFamily
