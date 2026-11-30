import Petersen.AxialParityMinimum

/-! # The pure cubic at both test axes for arbitrary c and d -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open MetricFamily Filter Topology Metric
open scoped ContDiff

private theorem cd_linear (c d : ℝ) : cdDirection c d = c • cdDirection 1 0 + d • cdDirection 0 1 := by
  ext i
  fin_cases i <;> simp [cdDirection,Matrix.cons_val_two,Matrix.cons_val_three]

/-- The actual minimizing graph has quadratic coefficient zero and cubic coefficient c d²/144 at every
generic relative phase of both axial charts, throughout the pure c,d family. -/
theorem pure_axial_cubic :
    ∃ (g : AmplitudeSpace → TotalMetric) (b : AmplitudeSpace → BaseMetric),
      (∀ v, ProjectionSubmersion (g v) (b v)) ∧ RealizesRays g ∧
      ∀ a b z (h : GenericAngle a b z) (ax : Axis),
        let hc : a^2+b^2=1 := by linarith only [h.sin_sq,h.cos_sq]
        let u := fun (w : AmplitudeSpace) (v : Vec) => intrinsicAxialGraph (g w) ax hc v
        ∃ (φ : AmplitudeSpace → Vec) (r : ℝ), 0<r ∧ φ 0=0 ∧ ContDiffAt ℝ ∞ φ 0 ∧
          (∀ᶠ w in 𝓝 0, IsMinOn (u w) (closedBall 0 r) (φ w)) ∧
          ∀ c d : ℝ, let μ (q : ℝ) := u (q • cdDirection c d) (φ (q • cdDirection c d))
            iteratedDeriv 2 μ 0 / 2 = 0 ∧ iteratedDeriv 3 μ 0 / 6 = c*d^2/144 := by
  obtain ⟨g,b,hproj,hrays,hreg,h₀,haxes⟩ := amplitude_axial_coefficients
  refine ⟨g,b,hproj,hrays,?_⟩
  intro a b z h ax
  dsimp only
  have hc : a^2+b^2=1 := by linarith only [h.sin_sq,h.cos_sq]
  obtain ⟨φ,r,hr,hφ,hsm,hm,hj,h₂,hcert⟩ := haxes a b z h ax
  refine ⟨φ,r,hr,hφ,hsm,hm,?_⟩
  let m (w : AmplitudeSpace) := intrinsicAxialGraph (g w) ax hc (φ w)
  let T := iteratedFDeriv ℝ 3 m 0
  let U := cdDirection 1 0
  let V := cdDirection 0 1
  have jets (n : ℕ) (w : AmplitudeSpace) : iteratedDeriv n (fun q : ℝ => m (q • w)) 0 =
      iteratedFDeriv ℝ n m 0 (fun _ => w) := hj n w
  have heven (n : ℕ) (c d : ℝ) : iteratedFDeriv ℝ n m 0 (fun _ => c • U + (-d) • V) =
      iteratedFDeriv ℝ n m 0 (fun _ => c • U + d • V) := by
    rw [←cd_linear,←cd_linear,←jets,←jets]
    exact (reduced_even hrays ax hc hr hφ hsm.continuousAt hm c d).iteratedDeriv_eq n
  have hzero (n : ℕ) : iteratedFDeriv ℝ n m 0 (fun _ => U) = 0 := by
    rw [←jets]
    have he := reduced_pureC hrays hreg h₀ h ax hr hφ hsm.continuousAt 1 hm
    exact (he.iteratedDeriv_eq n).trans (by simp)
  have hsum : U+V=axialDirection := by
    simpa only [one_smul] using (cd_linear 1 1).symm
  have hunit : T (fun _ => U+V)/6=1/144 := by rw [hsum]; exact hcert
  have hquad : iteratedFDeriv ℝ 2 m 0 (fun _ => U+V)=0 := by
    rw [hsum]; exact (div_eq_zero_iff.mp h₂).resolve_right (by norm_num)
  intro c d
  constructor
  · rw [jets,cd_linear,CubicSelection.pure_quadratic_of_even _ U V (hzero 2) (heven 2),hquad,mul_zero,zero_div]
  · rw [jets,cd_linear,CubicSelection.pure_cubic_of_even _ U V (hzero 3) (heven 3)]
    calc c*d^2*T (fun _ => U+V)/6 = c*d^2*(T (fun _ => U+V)/6) := by ring
         _ = _ := by rw [hunit]; ring

end Petersen.Certificate.BackgroundJets
