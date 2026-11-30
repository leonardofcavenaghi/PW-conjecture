import Petersen.GaugeComparisonPlane

/-! # Mixed curvature variation in affine plane graph coordinates -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace Petersen.GaugeComparison
open FlatCoordinates LocalComparison

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coordinate curvature of a plane given by its two affine graph vectors. -/
def graphCurvature (G : Family) (x X Y : E₄) (A B : V →L[ℝ] E₄) (p : ℝ × V) : ℝ :=
  coordinateCurvature (slice G p.1) x (affine X A p.2) (affine Y B p.2)

private def triple (G : Family) (x : E₄) (i j : FrameIndex) (a b c d : E₄) (s : ℝ) : ℝ :=
  (metricMatrix (slice G s) x)⁻¹ i j *
    (christoffel (slice G s) x a b (coordBasis i) * christoffel (slice G s) x c d (coordBasis j))

private def firstProduct (I J f g p q : ℝ) := J*(f*g)+I*(p*g+f*q)
private def firstTriple (G : Family) (x : E₄) (i j : FrameIndex) (a b c d : E₄) : ℝ :=
  let I := fun s => (metricMatrix (slice G s) x)⁻¹ i j
  let C := christoffel (slice G 0) x
  let P := christoffel (slice (timeD G) 0) x
  firstProduct (I 0) (deriv I 0) (C a b (coordBasis i)) (C c d (coordBasis j))
    (P a b (coordBasis i)) (P c d (coordBasis j))

private theorem triple_deriv {G : Family} (hg : ContDiff ℝ ∞ G) (x : E₄)
    (hn : (metricMatrix (slice G 0) x).det ≠ 0) (i j : FrameIndex) (a b c d : E₄) :
    HasDerivAt (triple G x i j a b c d) (firstTriple G x i j a b c d) 0 := by
  simpa only [triple,firstTriple,firstProduct] using
    ((inverse_smooth hg x hn i j).differentiableAt (by simp)).hasDerivAt.mul
      ((gamma_deriv hg 0 x a b (coordBasis i)).mul (gamma_deriv hg 0 x c d (coordBasis j)))

theorem curvature_deriv {G : Family} (hg : ContDiff ℝ ∞ G) (x X Y : E₄)
    (hn : (metricMatrix (slice G 0) x).det ≠ 0) :
    HasDerivAt (fun s => coordinateCurvature (slice G s) x X Y)
      (principalCurvature (slice (timeD G) 0) x X Y +
        ∑ i, ∑ j, (firstTriple G x i j X Y X Y - firstTriple G x i j X X Y Y)) 0 := by
  have h := (principal_deriv hg 0 x X Y).add <| HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (triple_deriv hg x hn i j X Y X Y).sub (triple_deriv hg x hn i j X X Y Y)
  simpa only [coordinateCurvature,triple,mul_sub] using h

/-- On a parallel tangent frame the full first curvature derivative equals
the intrinsic linear curvature operator on the first metric coefficient. -/
theorem curvature_deriv_principal {G : Family} (hg : ContDiff ℝ ∞ G) {S : Submodule ℝ E₄}
    {x X Y : E₄} (hX : X ∈ S) (hY : Y ∈ S)
    (hn : (metricMatrix (slice G 0) x).det ≠ 0)
    (hΓ : ∀ U ∈ S, ∀ V ∈ S, ∀ W, christoffel (slice G 0) x U V W = 0) :
    HasDerivAt (fun s => coordinateCurvature (slice G s) x X Y)
      (principalCurvature (slice (timeD G) 0) x X Y) 0 := by
  simpa only [firstTriple,firstProduct,hΓ X hX Y hY,hΓ X hX X hX,hΓ Y hY Y hY,
    mul_zero,zero_mul,add_zero,sub_self,Finset.sum_const_zero] using curvature_deriv hg x X Y hn

/-- Along a totally geodesic flat coordinate plane, a first metric
variation with parallel tangential restriction gives zero curvature variation. -/
theorem curvature_deriv_of_parallel {G : Family} (hg : ContDiff ℝ ∞ G) {S : Submodule ℝ E₄}
    {x X Y : E₄} (hx : x ∈ S) (hX : X ∈ S) (hY : Y ∈ S)
    (hn : (metricMatrix (slice G 0) x).det ≠ 0)
    (hΓ : ∀ U ∈ S, ∀ V ∈ S, ∀ W, christoffel (slice G 0) x U V W = 0)
    (hp : ParallelRestriction S (slice (timeD G) 0)) :
    HasDerivAt (fun s => coordinateCurvature (slice G s) x X Y) 0 0 := by
  have hpr : principalCurvature (slice (timeD G) 0) x X Y = 0 := principal_zero (slice_smooth (d_smooth hg _) 0) hp hx hX hY
  simpa only [hpr] using curvature_deriv_principal hg hX hY hn hΓ

private theorem firstProduct_diff (I J K : ℝ) {f g p q u v : V → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (hp : DifferentiableAt ℝ p 0) (hq : DifferentiableAt ℝ q 0)
    (hu : DifferentiableAt ℝ u 0) (hv : DifferentiableAt ℝ v 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (hp₀ : p 0 = u 0) (hq₀ : q 0 = v 0) :
    HasFDerivAt (𝕜 := ℝ) (fun z =>
      firstProduct I J (f z) (g z) (p z) (q z) - firstProduct I K (f z) (g z) (u z) (v z)) 0 0 := by
  let h (c : ℝ) {a b : V → ℝ} (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b 0) :=
    ((hf.hasFDerivAt.mul hg.hasFDerivAt).const_mul c).add
      (((ha.hasFDerivAt.mul hg.hasFDerivAt).add (hf.hasFDerivAt.mul hb.hasFDerivAt)).const_mul I)
  simpa [firstProduct,hf₀,hg₀,hp₀,hq₀] using (h J hp hq).sub (h K hu hv)

private theorem firstTriple_diff {G H : Family} (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H)
    {T : Submodule ℝ E₄} {Ω : Set E₄} (hΩ : IsOpen Ω)
    (hj : VanishingJets T Ω (slice (firstDifference G H) 0))
    (hbg : slice G 0 = slice H 0) {x a b c d : E₄} (hx : x ∈ Ω) (ht : x ∈ T)
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hpar : ∀ a ∈ T, ∀ b ∈ T, ∀ c, christoffel (slice G 0) x a b c = 0)
    (i j : FrameIndex) (A B C D : V →L[ℝ] E₄) :
    HasFDerivAt (𝕜 := ℝ) (fun z =>
      firstTriple G x i j (affine a A z) (affine b B z) (affine c C z) (affine d D z) -
      firstTriple H x i j (affine a A z) (affine b B z) (affine c C z) (affine d D z)) 0 0 := by
  have he (a b : E₄) (ha : a ∈ T) (hb : b ∈ T) (N : E₄) :
      christoffel (slice (timeD G) 0) x a b N = christoffel (slice (timeD H) 0) x a b N := by
    apply sub_eq_zero.mp
    rw [← gamma_sub (timeD_smooth hg) (timeD_smooth hh)]
    exact hj.christoffel_zero (slice_smooth ((timeD_smooth hg).sub (timeD_smooth hh)) _) hΩ hx ht ha hb N
  simp only [firstTriple,←hbg]
  apply firstProduct_diff
  · exact (gamma_plane_smooth hg ..).differentiable (by simp) 0
  · exact (gamma_plane_smooth hg ..).differentiable (by simp) 0
  · exact (gamma_plane_smooth (timeD_smooth hg) ..).differentiable (by simp) 0
  · exact (gamma_plane_smooth (timeD_smooth hg) ..).differentiable (by simp) 0
  · exact (gamma_plane_smooth (timeD_smooth hh) ..).differentiable (by simp) 0
  · exact (gamma_plane_smooth (timeD_smooth hh) ..).differentiable (by simp) 0
  · simpa using hpar a ha b hb (coordBasis i)
  · simpa using hpar c hc d hd (coordBasis j)
  · simpa using he a b ha hb (coordBasis i)
  · simpa using he c d hc hd (coordBasis j)

/-- The actual plane derivative of the first curvature variation agrees for both families. -/
theorem graph_mixed {G H : Family} (hg : ContDiff ℝ ∞ G) (hh : ContDiff ℝ ∞ H)
    {T : Submodule ℝ E₄} {Ω : Set E₄} (hΩ : IsOpen Ω)
    (hj : VanishingJets T Ω (slice (firstDifference G H) 0))
    (hbg : slice G 0 = slice H 0) {x X Y : E₄} (hx : x ∈ Ω) (ht : x ∈ T) (hX : X ∈ T) (hY : Y ∈ T)
    (hn : (metricMatrix (slice G 0) x).det ≠ 0)
    (hpar : ∀ a ∈ T, ∀ b ∈ T, ∀ c, christoffel (slice G 0) x a b c = 0)
    (A B : V →L[ℝ] E₄) :
    HasFDerivAt (𝕜 := ℝ) (fun z => timeVariation (graphCurvature G x X Y A B) z -
      timeVariation (graphCurvature H x X Y A B) z) 0 0 := by
  have hΔ : ContDiff ℝ ∞ (firstDifference G H) := (timeD_smooth hg).sub (timeD_smooth hh)
  have hp := principal_plane_zero hΔ hΩ hj hx ht hX hY A B
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (firstTriple_diff hg hh hΩ hj hbg hx ht hX hY hX hY hpar i j A B A B).sub
        (firstTriple_diff hg hh hΩ hj hbg hx ht hX hX hY hY hpar i j A A B B)
  convert hp.add hs using 1
  · funext z
    simp only [timeVariation,graphCurvature,(curvature_deriv hg _ _ _ hn).deriv,
      (curvature_deriv hh _ _ _ (hbg ▸ hn)).deriv]
    have he := (Expression.principal (affine X A z) (affine Y B z)).spatial_sub
      (timeD_smooth hg) (timeD_smooth hh) 0 x
    simp only [Expression.principal_eval] at he
    simp only [Pi.add_apply,Pi.sub_apply,firstDifference,he]
    simp only [Finset.sum_sub_distrib]
    ring
  · simp

end Petersen.GaugeComparison
