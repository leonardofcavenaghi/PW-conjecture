import Petersen.CertificateMetricRay

/-! # Two spatial Taylor coefficients of inverses of two-dimensional blocks -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂ Matrix Filter Topology
open scoped ContDiff Matrix

abbrev JetBlock := Fin 2 → Fin 2 → Jet₂
abbrev RealBlock := Matrix (Fin 2) (Fin 2) ℝ

def jetProd (A B : JetBlock) (i j : Fin 2) := A i 0*B 0 j + A i 1*B 1 j
def jetId : JetBlock := fun i j => scalar (if i=j then 1 else 0)
def HasBlockJet (F : ℝ → RealBlock) (A : JetBlock) := ∀ i j, HasJet (fun t => F t i j) (A i j)

theorem HasJet.unique {f : ℝ → ℝ} {a b : Jet₂} (ha : HasJet f a) (hb : HasJet f b) : a=b := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  have : x=y := Subtype.ext (hx.trans hy.symm)
  rw [this]

theorem HasJet.value_zero {f : ℝ → ℝ} {a : Jet₂} (hf : HasJet f a) : a.value=f 0 := by
  obtain ⟨v,rfl,rfl⟩ := hf
  simp [ofSmooth]

theorem HasJet.congr_germ {f g : ℝ → ℝ} {a : Jet₂} (hf : HasJet f a) (h : f =ᶠ[𝓝 0] g) :
    HasJet g a := by
  obtain ⟨v,rfl,rfl⟩ := hf
  let w : smoothAtZero := ⟨g,(show ContDiffAt ℝ ∞ v.val 0 from v.property).congr_of_eventuallyEq h.symm⟩
  refine ⟨w,rfl,?_⟩
  have hw : w.val =ᶠ[𝓝 0] v.val := h.symm
  simp only [ofSmooth,taylor_congr hw]

theorem HasBlockJet.prod {F G : ℝ → RealBlock} {A B : JetBlock}
    (hf : HasBlockJet F A) (hg : HasBlockJet G B) : HasBlockJet (fun t => F t*G t) (jetProd A B) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hf i 0).mul (hg 0 j)).add ((hf i 1).mul (hg 1 j))

private theorem prod_assoc (A B C : JetBlock) : jetProd (jetProd A B) C = jetProd A (jetProd B C) := by
  funext i j
  change Jet₂.add (Jet₂.mul _ _) (Jet₂.mul _ _) = Jet₂.add (Jet₂.mul _ _) (Jet₂.mul _ _)
  simp [jetProd,(show ∀ x y : Jet₂, x+y=x.add y from fun _ _=>rfl),
    (show ∀ x y : Jet₂, x*y=x.mul y from fun _ _=>rfl),Jet₂.add,Jet₂.mul]
  constructor
  · ring
  constructor <;> ring

private theorem id_prod (A : JetBlock) : jetProd jetId A = A := by
  funext i j
  fin_cases i <;> simp [jetProd,jetId,scalar,(show ∀ x y : Jet₂, x+y=x.add y from fun _ _=>rfl),
    (show ∀ x y : Jet₂, x*y=x.mul y from fun _ _=>rfl),Jet₂.add,Jet₂.mul]

private theorem prod_id (A : JetBlock) : jetProd A jetId = A := by
  funext i j
  fin_cases j <;> simp [jetProd,jetId,scalar,(show ∀ x y : Jet₂, x+y=x.add y from fun _ _=>rfl),
    (show ∀ x y : Jet₂, x*y=x.mul y from fun _ _=>rfl),Jet₂.add,Jet₂.mul]

theorem HasBlockJet.eventually_invertible {F : ℝ → RealBlock} {A V : JetBlock}
    (hf : HasBlockJet F A) (hV : jetProd V A = jetId) : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 := by
  let V₀ : RealBlock := Matrix.of fun i j => (V i j).value
  have hleft : V₀ * F 0 = 1 := by
    ext i j
    have hij := congrArg (fun (m : JetBlock) => (m i j).value) hV
    simpa [V₀,jetProd,jetId,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,scalar,
      (show ∀ x y : Jet₂, x+y=x.add y from fun _ _=>rfl),
      (show ∀ x y : Jet₂, x*y=x.mul y from fun _ _=>rfl),Jet₂.add,Jet₂.mul,HasJet.value_zero (hf _ _)] using hij
  have hdet : (F 0).det ≠ 0 := by
    have hh := congrArg Matrix.det hleft
    rw [Matrix.det_mul,Matrix.det_one] at hh
    exact right_ne_zero_of_mul_eq_one hh
  have hs (i j) : ContDiffAt ℝ ∞ (fun t => F t i j) 0 := by
    obtain ⟨v, hv, _⟩ := hf i j
    exact hv ▸ v.property
  have hd : ContDiffAt ℝ ∞ (fun t => (F t).det) 0 := by
    simp only [Matrix.det_fin_two]
    exact ((hs 0 0).mul (hs 1 1)).sub ((hs 0 1).mul (hs 1 0))
  exact hd.continuousAt.eventually_ne hdet

/-- A jet left inverse is the spatial jet of the genuine matrix inverse.
Nonsingularity at the chart center follows from the same jet identity. -/
theorem HasBlockJet.inverse_and_right {F : ℝ → RealBlock} {A V : JetBlock}
    (hf : HasBlockJet F A) (hV : jetProd V A = jetId) : HasBlockJet (fun t => (F t)⁻¹) V ∧ jetProd A V = jetId := by
  have hdet := (hf.eventually_invertible hV).self_of_nhds
  have hs (i j) : ContDiffAt ℝ ∞ (fun t => F t i j) 0 := by
    obtain ⟨v, hv, _⟩ := hf i j
    exact hv ▸ v.property
  have hd : ContDiffAt ℝ ∞ (fun t => (F t).det) 0 := by
    simp only [Matrix.det_fin_two]
    exact ((hs 0 0).mul (hs 1 1)).sub ((hs 0 1).mul (hs 1 0))
  have hInv (i j) : ContDiffAt ℝ ∞ (fun t => (F t)⁻¹ i j) 0 := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_one, Matrix.submatrix_apply]
    exact (hd.inv hdet).mul (contDiffAt_const.mul (hs _ _))
  let E (i j : Fin 2) : smoothAtZero := ⟨fun t => (F t)⁻¹ i j,hInv i j⟩
  let J : JetBlock := fun i j => ofSmooth (E i j)
  have hj : HasBlockJet (fun t => (F t)⁻¹) J := fun i j => ⟨E i j,rfl,rfl⟩
  have hAJ : jetProd A J = jetId := by
    funext i j
    apply HasJet.unique ((hf.prod hj i j).congr_germ (g:=fun _ => if i=j then 1 else 0) ?_)
      (HasJet.const _)
    filter_upwards [hd.continuousAt.eventually_ne hdet] with t ht
    rw [(F t).mul_nonsing_inv (isUnit_iff_ne_zero.mpr ht), Matrix.one_apply]
  have heq : V=J := by rw [← prod_id V,← hAJ,← prod_assoc,hV,id_prod]
  exact heq.symm ▸ ⟨hj,hAJ⟩



/-- A row killing the mixed block at each spatial order is the jet of
the background Schur shift `-B C⁻¹`. -/
theorem HasBlockJet.shift {F B : ℝ → RealBlock} {C D V L : JetBlock}
    (hF : HasBlockJet F C) (hB : HasBlockJet B D) (hV : jetProd V C = jetId)
    (hL : ∀ i j, D i j + (L i 0*C 0 j + L i 1*C 1 j) = scalar 0) :
    HasBlockJet (fun t => -(B t*(F t)⁻¹)) L := by
  obtain ⟨hvi,hright⟩ := hF.inverse_and_right hV
  let N (A : JetBlock) : JetBlock := fun i j => scalar 0-A i j
  have hLC : jetProd L C = N D := by
    funext i j
    have h := hL i j
    change Jet₂.add (D i j) (jetProd L C i j) = scalar 0 at h
    change jetProd L C i j = Jet₂.sub (scalar 0) (D i j)
    cases hP : jetProd L C i j with
    | mk x y z =>
      rw [hP] at h
      simp only [Jet₂.add,scalar,Jet₂.mk.injEq] at h
      simp only [Jet₂.sub,scalar,Jet₂.mk.injEq]
      exact ⟨by linarith [h.1],by linarith [h.2.1],by linarith [h.2.2]⟩
  have hNV : jetProd (N D) V = N (jetProd D V) := by
    funext i j
    simp [N,jetProd,scalar,(show ∀ x y : Jet₂, x+y=x.add y from fun _ _=>rfl),
      (show ∀ x y : Jet₂, x-y=x.sub y from fun _ _=>rfl),
      (show ∀ x y : Jet₂, x*y=x.mul y from fun _ _=>rfl),Jet₂.add,Jet₂.sub,Jet₂.mul]
    constructor
    · ring
    constructor <;> ring
  have he : L=N (jetProd D V) := by rw [← prod_id L,← hright,← prod_assoc,hLC,hNV]
  rw [he]
  intro i j
  simpa only [N,Matrix.neg_apply,zero_sub] using (HasJet.const 0).sub (hB.prod hvi i j)

end Petersen.Certificate.BackgroundJets
