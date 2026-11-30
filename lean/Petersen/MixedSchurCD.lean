import Petersen.MixedSchurRows

/-! # The cd Schur remainder is quadratic in the tilt of the phase torus -/

noncomputable section
open Matrix Filter Topology
open scoped Matrix
namespace Petersen.GaugeComparison
open Background Perturbation MetricFamily
local notation "T" => Background.Total
local notation "V₃" => Background.Vec

/-- Splitting each fixed axis into its normal and in-plane components gives
an exact torus-constant term and a quadratic remainder. -/
theorem kv_split {p : T} {b : V₃} (hq : Equatorial p b) {t : ℝ} (ht : 0<t) (z w : V₃) :
    metric p ht (rotation p z) (V p w) =
      (z ⬝ᵥ b)*(w ⬝ᵥ b)/(2*(1+2*t)) +
        metric p ht (rotation p (transverseAxis b z)) (V p (transverseAxis b w)) := by
  let K := rotation p
  have hb (x : V₃) : metric p ht (K x) (V p b) = (x ⬝ᵥ b)/(2*(1+2*t)) := by
    have he : V p b = angular p b 0 1 := by simp [V,angular]
    rw [he]; change flat p ht (rotation p x) (angular p b 0 1) = _
    rw [rotation_flat_angular hq ht]; ring
  have hv (x : V₃) : metric p ht (K b) (V p x) = (x ⬝ᵥ b)/(2*(1+2*t)) := by
    have he : K b = angular p b 1 1 := by simp [K,rotation,angular]
    rw [metric_symmetric,he]; change flat p ht (V p x) (angular p b 1 1) = _
    rw [V_flat_angular hq ht]; field_simp [show 1+2*t ≠ 0 by linarith]; ring
  have vsplit (x : V₃) : V p (transverseAxis b x) = V p x-(x ⬝ᵥ b) • V p b := by
    apply Prod.ext (by simp [V])
    change (x-(x ⬝ᵥ b) • b) ⨯₃ p.2 = x ⨯₃ p.2 - (x ⬝ᵥ b) • (b ⨯₃ p.2)
    simp
  change metric p ht (K z) _ = _ + metric p ht (K _) _
  simp only [←Cheeger.ambientForm_apply ht] at hb hv ⊢
  rw [vsplit]; simp only [transverseAxis,map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,hb,hv,hq.axis_unit]; ring

/-- One ordered cd contraction of `D₁ C₀⁻¹ D₁ᵀ` in the actual tangent frame.
The other is obtained by swapping u,v and symmetry of the vertical inverse. -/
theorem cd_schur_entry (p : Petersen.Total) {b : V₃} (hq : Equatorial (Cheeger.ambientPoint p) b)
    {t : ℝ} (ht : 0<t) (a : Amplitudes) (f : Petersen.Total → CorrectionValues) (w z : V₃) (u v : ℝ) :
    let P := Cheeger.ambientPoint p
    let c := horizontalScale t u*horizontalScale t v*(z ⬝ᵥ b)*(w ⬝ᵥ b)/2
    Schur.pair (verticalBlock ht a f 0 p)⁻¹ (verticalRow p (horizontalAngular P b t u) (cTerm P ht z))
      (verticalRow p (horizontalAngular P b t v) (dTerm P ht w z)) =
      c*((z ⬝ᵥ b)^2/(2*(1+2*t))) + c*metric P ht (rotation P (transverseAxis b z)) (V P (transverseAxis b z)) := by
  dsimp only
  rw [schur_d_contraction p hq ht,(horizontal_rows hq ht w z u _).1]
  change _*(_*metric _ ht _ _) = _
  rw [kv_split hq ht z z]; ring

/-- Uniform O(ρ) error in the Schur contraction after subtracting its parallel
angular part, directly across all flags including diagonal configurations. -/
theorem cd_schur_uniform {t : ℝ} (ht : 0<t) (u v : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : FlatLocus.Flag) (a : Amplitudes) (f : Petersen.Total → CorrectionValues),
      let p := FlatLocus.base q
      let P := Cheeger.ambientPoint p
      let b := FlatLocus.axis q
      let c := horizontalScale t u*horizontalScale t v*(ez ⬝ᵥ b)*(ex ⬝ᵥ b)/2
      |Schur.pair (verticalBlock ht a f 0 p)⁻¹ (verticalRow p (horizontalAngular P b t u) (cTerm P ht ez))
        (verticalRow p (horizontalAngular P b t v) (dTerm P ht ex ez)) - c*((ez ⬝ᵥ b)^2/(2*(1+2*t)))| ≤ M*FlatLocus.rho ⟦q⟧ := by
  let P (q : FlatLocus.Flag) := Cheeger.ambientPoint (FlatLocus.base q)
  let R (q : FlatLocus.Flag) := Cheeger.rotationL (P q)
  let G (q : FlatLocus.Flag) := Cheeger.ambientForm t (P q)
  let c (q : FlatLocus.Flag) := horizontalScale t u*horizontalScale t v*(ez ⬝ᵥ FlatLocus.axis q)*(ex ⬝ᵥ FlatLocus.axis q)/2
  let B (q : FlatLocus.Flag) := |c q| *‖G q‖*‖R q‖^2
  have hP : Continuous P := Cheeger.ambientPoint_smooth.continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hG : Continuous G := (Cheeger.ambientForm_smooth ht).continuous.comp hP
  have hR : Continuous R := Cheeger.rotationL.continuous.comp hP
  have hc : Continuous c := by unfold c FlatLocus.axis Cheeger.point; fun_prop
  have hGN : Continuous (fun q => ‖G q‖) := Continuous.norm (E:=T →L[ℝ] T →L[ℝ] ℝ) (f:=G) hG
  have hRN : Continuous (fun q => ‖R q‖) := Continuous.norm (E:=V₃ →L[ℝ] T) (f:=R) hR
  have hB : Continuous B := by
    unfold B
    apply Continuous.mul
    · apply Continuous.mul hc.abs hGN
    · exact hRN.pow 2
  obtain ⟨M,hM⟩ := (isCompact_range hB).isBounded.exists_norm_le
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro q a f
  let z := transverseAxis (FlatLocus.axis q) ez
  have hv : ‖V (P q) z‖ ≤ ‖R q z‖ := by
    change max ‖(0:V₃)‖ ‖_‖ ≤ max ‖_‖ ‖_‖
    rw [norm_zero,max_eq_right (norm_nonneg _)]; exact le_max_right _ _
  have hmetric : |metric (P q) ht (rotation (P q) z) (V (P q) z)| ≤ ‖G q‖*‖R q‖^2*‖z‖^2 := by
    rw [←Cheeger.ambientForm_apply ht,←Real.norm_eq_abs]
    change ‖G q (R q z) (V (P q) z)‖ ≤ _
    calc
      _ ≤ ‖G q‖*‖R q z‖*‖V (P q) z‖ := (ContinuousLinearMap.le_opNorm₂ _ _ _).trans_eq (by ring)
      _ ≤ ‖G q‖*(‖R q‖*‖z‖)*(‖R q‖*‖z‖) := by gcongr <;> first | exact (R q).le_opNorm z | exact hv.trans ((R q).le_opNorm z)
      _ = _ := by ring
  have hz : ‖z‖^2 ≤ FlatLocus.rho ⟦q⟧ := (Real.le_sqrt (norm_nonneg _) (FlatLocus.rho_nonneg _)).mp (transverse_north_norm q)
  have hbound : B q ≤ max M 0 := (le_abs_self _).trans ((hM _ (Set.mem_range_self q)).trans (le_max_left _ _))
  dsimp only; rw [cd_schur_entry _ (FlatLocus.equatorial q) ht,add_sub_cancel_left,abs_mul]
  change |c q| * |metric (P q) ht (rotation (P q) z) (V (P q) z)| ≤ _
  calc _ ≤ |c q| *(‖G q‖*‖R q‖^2*‖z‖^2) := by gcongr
       _ = B q*‖z‖^2 := by dsimp [B]; ring
       _ ≤ max M 0*FlatLocus.rho ⟦q⟧ := mul_le_mul hbound hz (sq_nonneg _) (le_max_right _ _)

end Petersen.GaugeComparison
