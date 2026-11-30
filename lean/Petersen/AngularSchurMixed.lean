import Petersen.AngularSchurSecond
import Petersen.MixedSchurAB

/-! # Exact mixed coefficients of the second Schur tensor on every angular torus -/

noncomputable section
open Matrix
open scoped Matrix
namespace Petersen.GaugeComparison
open AngularChart AngularVariation Background Perturbation MetricFamily
local notation "T" => Background.Total

private theorem background_vertical_eq {t : ℝ} (ht : 0<t) (a a' : Amplitudes)
    (f : Petersen.Total → CorrectionValues) (p : Petersen.Total) :
    verticalBlock ht a f 0 p=verticalBlock ht a' f 0 p := by ext i j; simp [verticalBlock,prescribed_zero]

def mixedGram (p : Petersen.Total) (C : Block) (F G : Tensor) (U W : T) : ℝ :=
  Schur.pair C (verticalRow p U F) (verticalRow p W G) +
  Schur.pair C (verticalRow p W F) (verticalRow p U G)

private theorem gram_polarization (p : Petersen.Total) {C : Block} (hC : C.IsSymm) (F G : Tensor) (U W : T) :
    (Schur.pair C (verticalRow p U (F+G)) (verticalRow p W (F+G))-
      Schur.pair C (verticalRow p U (F-G)) (verticalRow p W (F-G)))/2=mixedGram p C F G U W := by
  have hs := dotProduct_transpose_mulVec C (verticalRow p U G) (verticalRow p W F)
  simp only [hC.eq] at hs
  have ha (X) : verticalRow p X (F+G)=verticalRow p X F+verticalRow p X G := by funext i; rfl
  have hb (X) : verticalRow p X (F-G)=verticalRow p X F-verticalRow p X G := by funext i; rfl
  simp only [mixedGram,Schur.pair,ha,hb,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,hs]
  ring

private theorem ordered_cd {P : T} {t : ℝ} (ht : 0<t)
    (f : CorrectionValues) (U W : T) :
    (second P ht ⟨0,0,1,1⟩ f U W-second P ht ⟨0,0,1,-1⟩ f U W)/2=
      metric P ht (rotation P ez) (rotation P ex) * dTerm P ht ez ez U W := by
  simp [second,dTerm]

/-- The coefficient multiplying cd in the full second tensor is the explicit
prescribed entry plus the two ordered Schur contractions. -/
theorem mixed_cd_second {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (f : Petersen.Total → CorrectionValues) (hf : SmoothCorrections f) (U W q : Angle) :
    let p := sphereParam hp (angleInclude q)
    let Q := torusPoint P b q
    let H := horizontalAngular Q b t
    let K := rotation Q
    let coefficient := metric Q ht (K ez) (K ex)
    let Z := dTerm Q ht ez ez
    (secondAngular hp ht ⟨0,0,1,1⟩ f U W q-secondAngular hp ht ⟨0,0,1,-1⟩ f U W q)/2 =
      coefficient*Z (angular Q b U.1 U.2) (angular Q b W.1 W.2)+
      mixedGram p (verticalBlock ht ⟨0,0,0,0⟩ f 0 p)⁻¹ (cTerm Q ht ez) (dTerm Q ht ex ez) (H U.1) (H W.1) := by
  intro p Q H K coefficient Z
  let u := angular Q b U.1 U.2
  let w := angular Q b W.1 W.2
  let C := (verticalBlock ht ⟨0,0,0,0⟩ f 0 p)⁻¹
  have hv : C.IsSymm := by change (verticalBlock ht _ f 0 p)⁻¹ᵀ=_; rw [Matrix.transpose_nonsing_inv,(vertical_symmetric ht _ f 0 p).eq]
  let F := cTerm Q ht ez
  let G := dTerm Q ht ex ez
  let plus : Amplitudes := ⟨0,0,1,1⟩
  let minus : Amplitudes := ⟨0,0,1,-1⟩
  have hplus : first Q ht plus=F+G := by simp [F,G,cTerm,dTerm,first,plus]
  have hminus : first Q ht minus=F-G := by
    simp [F,G,cTerm,dTerm,first,minus]; module
  have hc (a : Amplitudes) : (verticalBlock ht a f 0 p)⁻¹=C := congrArg Inv.inv (background_vertical_eq ht a _ f p)
  have hq : Equatorial Q b := equatorial_param hp (angleVector q)
  have h₁ := secondAngular_schur hp ht plus f hf U W q
  have h₂ := secondAngular_schur hp ht minus f hf U W q
  let baseValue := Schur.pair (coeff (fun s=>baseBlock t plus s p.1) 2) (angularBaseCoords hp q U) (angularBaseCoords hp q W)
  change secondAngular _ _ plus _ _ _ _= second Q ht plus (f p) u w-second Q ht plus (f p) (H U.1) (H W.1)+baseValue+
      Schur.pair _ (verticalRow p _ (first Q ht plus)) (verticalRow p _ (first Q ht plus)) at h₁
  change secondAngular _ _ minus _ _ _ _= second Q ht minus (f p) u w-second Q ht minus (f p) (H U.1) (H W.1)+baseValue+
      Schur.pair _ (verticalRow p _ (first Q ht minus)) (verticalRow p _ (first Q ht minus)) at h₂
  rw [hplus,hc] at h₁; rw [hminus,hc] at h₂
  have a₁ := ordered_cd (P:=Q) ht (f p) u w
  have a₂ := ordered_cd (P:=Q) ht (f p) (H U.1) (H W.1)
  have a₃ := gram_polarization p hv F G (H U.1) (H W.1)
  have hz : Z (H U.1) (H W.1)=0 := by simp [Z,H,dTerm,sym_apply,(horizontal_duals hq ht _ _).2]
  change (second Q ht plus (f p) u w-second Q ht minus (f p) u w)/2=coefficient*Z u w at a₁
  change (second Q ht plus (f p) (H U.1) (H W.1)-second Q ht minus (f p) (H U.1) (H W.1))/2=coefficient*Z (H U.1) (H W.1) at a₂
  rw [hz,mul_zero] at a₂
  change (secondAngular _ _ plus _ _ _ _-secondAngular _ _ minus _ _ _ _)/2=coefficient*Z u w+mixedGram p C F G (H U.1) (H W.1)
  rw [h₁,h₂]
  linarith only [a₁,a₂,a₃]

/-- The variable-axis and constant-axis first tensors, before Schur completion. -/
def abFirst (Q : T) {t : ℝ} (ht : 0<t) (a b : ℝ) : Tensor := a • tensorA Q ht+b • tensorB Q ht
def cdFirst (Q : T) {t : ℝ} (ht : 0<t) (c d : ℝ) : Tensor := c • cTerm Q ht ez+d • dTerm Q ht ex ez

def abDSecond (Q : T) {t : ℝ} (ht : 0<t) (a b d : ℝ) (f : CorrectionValues) : Tensor :=
  let v := fun e=>flat Q ht (V Q e)
  (2*a*d*f.ad) • sym (v ex) (v ez)+(2*b*d*f.bd) • sym (v ey) (v ez)

private theorem abD_second_diff (Q : T) {t : ℝ} (ht : 0<t) (a b c d : ℝ) (f : CorrectionValues) (U W : T) :
    (second Q ht ⟨a,b,c,d⟩ f U W-second Q ht ⟨-a,-b,c,d⟩ f U W)/2=abDSecond Q ht a b d f U W := by
  simp [second,abDSecond]; ring

private theorem gram_swap (p : Petersen.Total) {C : Block} (hC : C.IsSymm) (F G : Tensor) (U W : T) :
    mixedGram p C F G U W=mixedGram p C G F U W := by
  have hs (x y : Components) : Schur.pair C x y=Schur.pair C y x := by
    simpa only [Schur.pair,hC.eq] using dotProduct_transpose_mulVec C x y
  unfold mixedGram
  rw [hs (verticalRow p U F),hs (verticalRow p W F),add_comm]

/-- Simultaneous polarization in (A,B) and (c,d). This one identity extracts
all four cross terms from the actual second tensor. Only the ad/bd correction
functions occur in the prescribed part. -/
theorem mixed_ab_cd_second {P : T} {b : Vec} (hp : Equatorial P b) {t : ℝ} (ht : 0<t)
    (A B c d : ℝ) (f : Petersen.Total → CorrectionValues) (hf : SmoothCorrections f) (U W q : Angle) :
    let p := sphereParam hp (angleInclude q)
    let Q := torusPoint P b q
    let H := horizontalAngular Q b t
    (secondAngular hp ht ⟨A,B,c,d⟩ f U W q-secondAngular hp ht ⟨-A,-B,c,d⟩ f U W q)/2 =
      abDSecond Q ht A B d (f p) (angular Q b U.1 U.2) (angular Q b W.1 W.2)+
      mixedGram p (verticalBlock ht ⟨0,0,0,0⟩ f 0 p)⁻¹ (abFirst Q ht A B) (cdFirst Q ht c d) (H U.1) (H W.1) := by
  intro p Q H
  let u := angular Q b U.1 U.2
  let w := angular Q b W.1 W.2
  let C := (verticalBlock ht ⟨0,0,0,0⟩ f 0 p)⁻¹
  let F := cdFirst Q ht c d
  let G := abFirst Q ht A B
  let Z := abDSecond Q ht A B d (f p)
  let plus : Amplitudes := ⟨A,B,c,d⟩
  let minus : Amplitudes := ⟨-A,-B,c,d⟩
  have hv : C.IsSymm := by change (verticalBlock ht _ f 0 p)⁻¹ᵀ=_; rw [Matrix.transpose_nonsing_inv,(vertical_symmetric ht _ f 0 p).eq]
  have hplus : first Q ht plus=F+G := by simp only [F,G,cdFirst,abFirst,cTerm,dTerm,first,plus]; abel
  have hminus : first Q ht minus=F-G := by
    apply LinearMap.ext; intro U; apply LinearMap.ext; intro W
    simp only [F,G,cdFirst,abFirst,cTerm,dTerm,first,minus,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  have hc (a : Amplitudes) : (verticalBlock ht a f 0 p)⁻¹=C := congrArg Inv.inv (background_vertical_eq ht a _ f p)
  have hq : Equatorial Q b := equatorial_param hp (angleVector q)
  have h₁ := secondAngular_schur hp ht plus f hf U W q
  have h₂ := secondAngular_schur hp ht minus f hf U W q
  let baseValue := Schur.pair (coeff (fun s=>baseBlock t plus s p.1) 2) (angularBaseCoords hp q U) (angularBaseCoords hp q W)
  change secondAngular _ _ plus _ _ _ _= second Q ht plus (f p) u w-second Q ht plus (f p) (H U.1) (H W.1)+baseValue+
      Schur.pair _ (verticalRow p _ (first Q ht plus)) (verticalRow p _ (first Q ht plus)) at h₁
  change secondAngular _ _ minus _ _ _ _= second Q ht minus (f p) u w-second Q ht minus (f p) (H U.1) (H W.1)+baseValue+
      Schur.pair _ (verticalRow p _ (first Q ht minus)) (verticalRow p _ (first Q ht minus)) at h₂
  rw [hplus,hc] at h₁; rw [hminus,hc] at h₂
  have a₁ := abD_second_diff Q ht A B c d (f p) u w
  have a₂ := abD_second_diff Q ht A B c d (f p) (H U.1) (H W.1)
  have a₃ := gram_polarization p hv F G (H U.1) (H W.1)
  rw [gram_swap p hv] at a₃
  have hz : Z (H U.1) (H W.1)=0 := by simp [Z,H,abDSecond,sym_apply,(horizontal_duals hq ht _ _).2]
  change (second Q ht plus (f p) u w-second Q ht minus (f p) u w)/2=Z u w at a₁
  change (second Q ht plus (f p) (H U.1) (H W.1)-second Q ht minus (f p) (H U.1) (H W.1))/2=Z (H U.1) (H W.1) at a₂
  rw [hz] at a₂
  change (secondAngular _ _ plus _ _ _ _-secondAngular _ _ minus _ _ _ _)/2=Z u w+mixedGram p C G F (H U.1) (H W.1)
  rw [h₁,h₂]
  linarith only [a₁,a₂,a₃]

end Petersen.GaugeComparison
