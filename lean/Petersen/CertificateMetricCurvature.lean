import Petersen.CertificateRiemannPrincipal
import Petersen.CertificateFlatSymbols
import Petersen.BackgroundCurvatureAssembly

/-! # Coordinate curvature for a metric family given by its spatial rays -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Filter Topology Matrix RayDerivatives Jet₂ BackgroundCurvature
open scoped Matrix ContDiff

abbrev RayMetric := Vec → ℝ → ℝ → Fin 4 → Fin 4 → ℝ

def spatialJet (F : RayMetric) (q : ℝ) (d : Vec) (i j : Fin 4) : Jet₂ :=
  let f t := F d t q i j
  ⟨f 0,coeffAt 1 f,coeffAt 2 f⟩

def centerGram (F : RayMetric) (q : ℝ) : Mat₄ := Matrix.of fun i j=>F 0 0 q i j

def metricCurvature (F : RayMetric) (q : ℝ) (i j k l : Fin 4) :=
  jetRiemann (spatialJet F q) (fun i j=>(centerGram F q)⁻¹ i j) i j k l

/-- Realization by a smooth coordinate metric identifies the arbitrary
coordinate-ray calculation with its genuine curvature. -/
theorem curvature_of_ray_metric {F : RayMetric} {q : ℝ} {G : E₄ → BackgroundCurvature.Bil}
    (hs : ContDiff ℝ ∞ G) (hsym : ∀ x a b,G x a b=G x b a)
    (h : ∀ d i j, (fun t : ℝ=>G (t • vector d) (axis i) (axis j)) =ᶠ[𝓝 0] fun t=>F d t q i j)
    (x y : Vec) :
    coordinateCurvature (FlatCoordinates.tensor G) 0 (vector x) (vector y)=
      jetNumerator (spatialJet F q) (fun i j=>(centerGram F q)⁻¹ i j) x y := by
  have hv (i j : Fin 4) : G 0 (axis i) (axis j)=centerGram F q i j := by
    simpa only [zero_smul,centerGram,Matrix.of_apply] using (h 0 i j).eq_of_nhds
  have hm : metricMatrix (FlatCoordinates.tensor G) 0=(centerGram F q).submatrix idx idx := by
    ext i j
    simpa [axis] using hv (idx i) (idx j)
  apply curvature_of_jets hs hsym _ _ _ x y
  · intro d i j
    let f (t : ℝ) := G (t • vector d) (axis i) (axis j)
    have hf : ContDiff ℝ ∞ f := ((hs.comp (contDiff_id.smul contDiff_const)).clm_apply contDiff_const).clm_apply contDiff_const
    refine ⟨⟨f,hf.contDiffAt⟩,rfl,?_⟩
    have hh := h d i j
    simp only [ofSmooth,spatialJet,taylor_coeff,Jet₂.mk.injEq]
    refine ⟨?_,?_,?_⟩
    · simpa [f] using hh.eq_of_nhds
    · exact congrArg (·/((1:ℕ).factorial:ℝ)) (hh.iteratedDeriv_eq 1)
    · exact congrArg (·/((2:ℕ).factorial:ℝ)) (hh.iteratedDeriv_eq 2)
  · intro i j
    simp [hm,Matrix.inv_submatrix_equiv]

def JointRay (F : RayMetric) := ∀ d i j, ContDiffAt ℝ ∞ (fun p : RaySpace => F d p.1 p.2 i j) (0,0)

private theorem spatial_under {F : RayMetric} (hf : JointRay F) (d : Vec) (i j : Fin 4) (m n : ℕ) :
    coeffAt m (fun q=>coeffAt n (fun t=>F d t q i j)) =
      coeffAt n (fun t=>coeffAt m (fun q=>F d t q i j)) := by
  have he := mixed_derivatives (hf d i j) n m
  simp only [coeffAt,div_eq_mul_inv,iteratedDeriv_mul_const_field]
  rw [he]
  ring

/-- The spatial jet of a parameter coefficient, known as a true jet in the
spatial variable, determines all commuted derivatives required by curvature. -/
structure ParamJet (F : RayMetric) (m : ℕ) (J : SpatialJets) : Prop where
  jet : ∀ d i j, HasJet (fun t=>coeffAt m (fun q=>F d t q i j)) (J d i j)

private theorem spatial_under_jet {F : RayMetric} (hf : JointRay F) {m : ℕ} {J : SpatialJets}
    (hj : ParamJet F m J) (d : Vec) (i j : Fin 4) (n : Fin 3) :
    coeffAt m (fun q=>coeffAt n (fun t=>F d t q i j)) = jetCoefficient (J d i j) n :=
  (spatial_under hf d i j m n).trans ((hj.jet d i j).coeffAt n)

private theorem spatial_regular {F : RayMetric} (hf : JointRay F) (d : Vec) (i j : Fin 4) (n : ℕ) :
    RegularRay (fun q=>coeffAt n (fun t=>F d t q i j)) :=
  (spatial_smooth (hf d i j) n).div_const _

private theorem gamma_regular {F : RayMetric} (hf : JointRay F) (i j k : Fin 4) :
    RegularRay (fun q=>jetGamma (spatialJet F q) i j k) := by
  let h := spatial_regular hf
  exact (((h _ _ _ 1).add (h _ _ _ 1)).sub (h _ _ _ 1)).div_const _

private theorem hess_regular {F : RayMetric} (hf : JointRay F) (i j k l : Fin 4) :
    RegularRay (fun q=>jetH (spatialJet F q) i j k l) := by
  let h := spatial_regular hf
  exact (((h _ _ _ 2).sub (h _ _ _ 2)).sub (h _ _ _ 2))

private theorem principal_regular {F : RayMetric} (hf : JointRay F) (i j k l : Fin 4) :
    RegularRay (fun q=>principalJet (spatialJet F q) i j k l) := by
  let h := hess_regular hf
  exact ((((h _ _ _ _).add (h _ _ _ _)).sub (h _ _ _ _)).sub (h _ _ _ _)).div_const _

private theorem gamma_under {F : RayMetric} (hf : JointRay F) {m : ℕ} {J : SpatialJets} (hj : ParamJet F m J)
    (i j k : Fin 4) : coeffAt m (fun q=>jetGamma (spatialJet F q) i j k)=jetGamma J i j k := by
  let h := spatial_regular hf
  simp only [jetGamma,jetD,spatialJet,coeffAt_div,coeffAt_sub m ((h _ _ _ 1).add (h _ _ _ 1)) (h _ _ _ 1),
    coeffAt_add m (h _ _ _ 1) (h _ _ _ 1),show ∀ d a b,
    coeffAt m (fun q=>coeffAt 1 (fun t=>F d t q a b))=(J d a b).linear from fun d a b=>spatial_under_jet hf hj d a b 1]

private theorem hess_under {F : RayMetric} (hf : JointRay F) {m : ℕ} {J : SpatialJets} (hj : ParamJet F m J)
    (i j k l : Fin 4) : coeffAt m (fun q=>jetH (spatialJet F q) i j k l)=jetH J i j k l := by
  let h := spatial_regular hf
  simp only [jetH,spatialJet,coeffAt_sub m ((h _ _ _ 2).sub (h _ _ _ 2)) (h _ _ _ 2),
    coeffAt_sub m (h _ _ _ 2) (h _ _ _ 2),show ∀ d a b,
    coeffAt m (fun q=>coeffAt 2 (fun t=>F d t q a b))=(J d a b).quadratic from fun d a b=>spatial_under_jet hf hj d a b 2]

private theorem principal_under {F : RayMetric} (hf : JointRay F) {m : ℕ} {J : SpatialJets} (hj : ParamJet F m J)
    (i j k l : Fin 4) : coeffAt m (fun q=>principalJet (spatialJet F q) i j k l)=principalJet J i j k l := by
  let h := hess_regular hf
  change coeffAt m (fun q=>(jetH (spatialJet F q) i l j k + jetH (spatialJet F q) j k i l -
    jetH (spatialJet F q) i k j l - jetH (spatialJet F q) j l i k)/2) = _
  rw [coeffAt_div,coeffAt_sub m (((h _ _ _ _).add (h _ _ _ _)).sub (h _ _ _ _)) (h _ _ _ _),
    coeffAt_sub m ((h _ _ _ _).add (h _ _ _ _)) (h _ _ _ _),coeffAt_add m (h _ _ _ _) (h _ _ _ _)]
  simp only [hess_under hf hj]
  rfl


def inverseVariation (F : RayMetric) (n : ℕ) (i j : Fin 4) :=
  coeffAt n (fun q=>(centerGram F q)⁻¹ i j)

private def gammaVariation (F : RayMetric) (n : ℕ) (i j k : Fin 4) :=
  coeffAt n (fun q=>jetGamma (spatialJet F q) i j k)

private theorem generic_convolution {F : RayMetric} (hf : JointRay F) (hdet : (centerGram F 0).det ≠ 0)
    (n : ℕ) (i j k l : Fin 4) :
    coeffAt n (fun q=>metricCurvature F q i j k l)=coeffAt n (fun q=>principalJet (spatialJet F q) i j k l)+
      ∑ a, ∑ b, ∑ u ∈ Finset.antidiagonal n, inverseVariation F u.1 a b *
        (∑ v ∈ Finset.antidiagonal u.2,
          (gammaVariation F v.1 i l a*gammaVariation F v.2 j k b-
           gammaVariation F v.1 i k a*gammaVariation F v.2 j l b)) := by
  have hm (a b : Fin 4) : RegularRay (fun q=>centerGram F q a b) :=
    (hf 0 a b).comp (f:=fun q=>(0,q)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hi := matrixInverse_smoothAt hm hdet
  have hg := gamma_regular hf
  let G q := jetGamma (spatialJet F q)
  let K (a b : Fin 4) (q : ℝ) := G q i l a*G q j k b-G q i k a*G q j l b
  have hk (a b) : RegularRay (K a b) := ((hg _ _ _).mul (hg _ _ _)).sub ((hg _ _ _).mul (hg _ _ _))
  have hv (a b) := (hi a b).mul (hk a b)
  have hu (a) := ContDiffAt.sum (s:=Finset.univ) (fun b _=>hv a b)
  change coeffAt n (fun q=>principalJet (spatialJet F q) i j k l + ∑ a, ∑ b,(centerGram F q)⁻¹ a b*K a b q) = _
  rw [coeffAt_add n (principal_regular hf i j k l) (ContDiffAt.sum (s:=Finset.univ) fun a _=>hu a)]
  congr 1
  rw [coeffAt_sum n Finset.univ (fun a _=>hu a)]
  apply Finset.sum_congr rfl; intro a _
  rw [coeffAt_sum n Finset.univ (fun b _=>hv a b)]
  apply Finset.sum_congr rfl; intro b _
  rw [coeffAt_mul n (hi a b) (hk a b)]
  apply Finset.sum_congr rfl; intro u _
  congr 1
  change coeffAt u.2 (fun q=>G q i l a*G q j k b-G q i k a*G q j l b) = _
  rw [coeffAt_sub _ ((hg _ _ _).mul (hg _ _ _)) ((hg _ _ _).mul (hg _ _ _)),
    coeffAt_mul _ (hg _ _ _) (hg _ _ _),coeffAt_mul _ (hg _ _ _) (hg _ _ _),Finset.sum_sub_distrib]
  rfl

theorem centerGram_eq {c s z : ℝ} (_h : GenericAngle c s z) {F : RayMetric}
    (h₀ : ParamJet F 0 (metricJet c s)) : centerGram F 0=gram c s := by
  ext i j
  exact (coeffAt_zero _).symm.trans (h₀.jet 0 i j).value_zero.symm

private theorem centerGram_data {c s z : ℝ} (h : GenericAngle c s z) {F : RayMetric}
    (h₀ : ParamJet F 0 (metricJet c s)) :
    (centerGram F 0).det ≠ 0 ∧ ∀ a b,inverseVariation F 0 a b=cometric c s a b := by
  have he : centerGram F 0=rayMatrix .x c s 0 := (centerGram_eq h h₀).trans (rayMatrix_zero h .x).symm
  refine ⟨he ▸ (rayMatrix_unit h .x).ne_zero,?_⟩
  intro a b
  rw [inverseVariation,coeffAt_zero,he,rayInverse_zero h]
  rfl

theorem curvature_zero_of_jets {c s z : ℝ} (h : GenericAngle c s z) {F : RayMetric} (hf : JointRay F)
    (h₀ : ParamJet F 0 (metricJet c s)) (i j k l : Fin 4) :
    coeffAt 0 (fun q=>metricCurvature F q i j k l)=riemann c s i j k l := by
  obtain ⟨hd,hI⟩ := centerGram_data h h₀
  rw [generic_convolution hf hd,principal_under hf h₀]
  simp only [Finset.antidiagonal_zero,Finset.sum_singleton,gammaVariation,gamma_under hf h₀,hI]
  rfl

theorem curvature_one_of_jets {c s z : ℝ} (h : GenericAngle c s z) {F : RayMetric} (hf : JointRay F)
    (h₀ : ParamJet F 0 (metricJet c s)) (C : Channel) (h₁ : ParamJet F 1 (firstTensor C c s)) (i j k l : Fin 4) :
    coeffAt 1 (fun q=>metricCurvature F q i j k l)=riemannFirst C c s (inverseVariation F 1) i j k l := by
  obtain ⟨hd,hI⟩ := centerGram_data h h₀
  rw [generic_convolution hf hd,principal_under hf h₁]
  change _ = principalJet (firstTensor C c s) i j k l + _
  congr 1
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  norm_num only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,Nat.reduceSub,Nat.sub_zero,gammaVariation,gamma_under hf h₀,gamma_under hf h₁,hI]
  simp only [show ∀ i j k,jetGamma (metricJet c s) i j k=gamma c s i j k from fun _ _ _=>rfl,
    show ∀ i j k,jetGamma (firstTensor C c s) i j k=firstGamma C c s i j k from fun _ _ _=>rfl]
  ring

theorem curvature_two_flat_of_jets {c s z : ℝ} (h : GenericAngle c s z) {F : RayMetric} (hf : JointRay F)
    (h₀ : ParamJet F 0 (metricJet c s)) (C : Channel) (h₁ : ParamJet F 1 (firstTensor C c s))
    {J : SpatialJets} (h₂ : ParamJet F 2 J) :
    coeffAt 2 (fun q=>metricCurvature F q 0 2 0 2) = principalJet J 0 2 0 2+
    ∑ a, ∑ b,cometric c s a b*(firstGamma C c s 0 2 a*firstGamma C c s 2 0 b-
      firstGamma C c s 0 0 a*firstGamma C c s 2 2 b) := by
  obtain ⟨hd,hI⟩ := centerGram_data h h₀
  rw [generic_convolution hf hd,principal_under hf h₂]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  have g00 (b) : jetGamma (metricJet c s) 0 0 b=0 := gamma_angular h 0 0 b
  have g02 (b) : jetGamma (metricJet c s) 0 2 b=0 := gamma_angular h 0 1 b
  have g20 (b) : jetGamma (metricJet c s) 2 0 b=0 := gamma_angular h 1 0 b
  have g22 (b) : jetGamma (metricJet c s) 2 2 b=0 := gamma_angular h 1 1 b
  norm_num only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,Nat.reduceSub,Nat.sub_zero,gammaVariation,gamma_under hf h₀,gamma_under hf h₁,
    hI,g00,g02,g20,g22,zero_mul,mul_zero,add_zero,sub_zero]
  rfl

end Petersen.Certificate.BackgroundJets
