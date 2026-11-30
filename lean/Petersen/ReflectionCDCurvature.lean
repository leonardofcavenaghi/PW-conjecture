import Petersen.ReflectionCDAssembly
import Petersen.IntrinsicDiagonalChart

/-! # Curvature parity of the genuine pure c,d family under equatorial reflection -/

noncomputable section
namespace Petersen.MetricFamily
open BackgroundCurvature Certificate.BackgroundJets Reflection Perturbation Matrix SphereChart Manifold Filter Topology
open scoped Matrix ContDiff

private theorem unit_north : ez ⬝ᵥ ez = 1 := by norm_num [ez,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]

def equatorReflection : Orthogonal :=
  let A := LinearEquiv.ofBijective (reflect ez) (Function.Involutive.bijective (reflect_involution unit_north))
  let L := Cheeger.coords.toLinearEquiv.trans (A.trans Cheeger.coords.symm.toLinearEquiv)
  L.isometryOfInner fun x y => by
    rw [Cheeger.inner_coords,Cheeger.inner_coords]
    change Cheeger.coords (Cheeger.coords.symm (reflect ez (Cheeger.coords x))) ⬝ᵥ
      Cheeger.coords (Cheeger.coords.symm (reflect ez (Cheeger.coords y))) = _
    rw [Cheeger.coords.apply_symm_apply,Cheeger.coords.apply_symm_apply,dot_reflect unit_north]

theorem equatorReflection_apply (v : Background.Vec) : ambientMap equatorReflection v = reflect ez v := by
  change Cheeger.coords (Cheeger.coords.symm (reflect ez (Cheeger.coords (Cheeger.coords.symm v)))) = _
  rw [Cheeger.coords.apply_symm_apply,Cheeger.coords.apply_symm_apply]

theorem equatorReflection_both (x : Background.Total) : ambientTotal equatorReflection x = both ez x :=
  Prod.ext (equatorReflection_apply _) (equatorReflection_apply _)

/-- The coordinate curvature numerator intertwines any pair of metrics related
by a simultaneous orthogonal map on the two sphere factors. -/
theorem orthogonal_curvature_transport (R : Orthogonal) {g k : TotalMetric}
    (h : ∀ p v w, g.inner (totalMap R p) (tangentChange R p v) (tangentChange R p w) = k.inner p v w)
    (p : Petersen.Total) (X Y : E₄) :
    curvatureNumerator g (totalMap R p) (tangentChange R p X) (tangentChange R p Y) =
      curvatureNumerator k p X Y := by
  let I := ContinuousLinearEquiv.refl ℝ E₄
  have eqn : ChartCurvature.pull (tangentChange R p) (radialField g (totalMap R p)) =
      ChartCurvature.pull I (radialField k p) := by
    funext x v w
    rw [pull_radial_apply,pull_radial_apply]
    let F := radialParam p
    have he : radialParam (totalMap R p) ∘ tangentChange R p = totalMap R ∘ F := funext (radial_map R p)
    have hf : ContMDiff 𝓘(ℝ,E₄) totalModel ∞ F := (inverseChart_smooth _).comp productChange_smooth.contMDiff
    have hd := mfderiv_comp x ((orthogonal_smooth R).mdifferentiable (by simp) (F x)) (hf.mdifferentiable (by simp) x)
    rw [orthogonal_differential] at hd
    change g.inner ((radialParam (totalMap R p) ∘ tangentChange R p) x) _ _ = k.inner (F x) _ _
    rw [he,hd]
    exact h _ _ _
  rw [← radial_curvature_in_frame,eqn]
  exact radial_curvature_in_frame k p I X Y

theorem pureCD_smoothTotal_reflect {t : ℝ} (ht : 0<t) (c d q : ℝ)
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) (hχ : ∀ p, (f p).chi=0)
    (hpos : FamilyPositive ht (pureCD c d) f q) (hneg : FamilyPositive ht (pureCD c (-d)) f q)
    (p : Petersen.Total) (X Y : E₄) :
    let R := equatorReflection
    curvatureNumerator (smoothTotal ht (pureCD c d) f q hf hpos) (totalMap R p)
      (tangentChange R p X) (tangentChange R p Y) =
    curvatureNumerator (smoothTotal ht (pureCD c (-d)) f q hf hneg) p X Y := by
  apply orthogonal_curvature_transport
  intro a v w
  simp only [smoothTotal_inner,ambientD_orthogonal,equatorReflection_both]
  simpa only [fullForm,blockCLM_apply] using pureCD_fullForm_reflect ht c d q
    ((ambient_totalMap _ a).trans (equatorReflection_both _)) hχ (Cheeger.ambientD a v) (Cheeger.ambientD a w)

/-- The sign-reflected curvature identity holds for every pair of realizations
of the prescribed pure-family blocks and all sufficiently small parameters. -/
theorem pureCD_curvature_reflect {t : ℝ} (ht : 0<t) (c d : ℝ)
    {f : Petersen.Total → CorrectionValues} (hf : SmoothCorrections f) (hχ : ∀ p, (f p).chi=0) :
    ∀ᶠ q in 𝓝 (0:ℝ), ∀ (g k : TotalMetric),
    (∀ p X Y, g.inner p X Y = assembled ht (pureCD c d) f q p X Y) →
    (∀ p X Y, k.inner p X Y = assembled ht (pureCD c (-d)) f q p X Y) →
    ∀ p X Y, curvatureNumerator g (totalMap equatorReflection p)
      (tangentChange equatorReflection p X) (tangentChange equatorReflection p Y) = curvatureNumerator k p X Y := by
  filter_upwards [eventually_vert_positive ht (pureCD c d) hf,eventually_vert_positive ht (pureCD c (-d)) hf]
    with q hp hn g k hg hk p X Y
  have eqn {a : Amplitudes} {m : TotalMetric} (ha : FamilyPositive ht a f q)
      (he : ∀ b v w, m.inner b v w = assembled ht a f q b v w) (b v w) :
      curvatureNumerator m b v w = curvatureNumerator (smoothTotal ht a f q hf ha) b v w := by
    have hc : chartMetric m b = chartMetric (smoothTotal ht a f q hf ha) b :=
      funext fun _ => funext fun _ => funext fun _ => (he _ _ _).trans (smoothTotal_assembled _ _ _ _ _ _ _ _ _).symm
    simp only [curvatureNumerator,hc]
  exact (eqn hp hg _ _ _).trans ((pureCD_smoothTotal_reflect ht c d q hf hχ hp hn p X Y).trans (eqn hn hk _ _ _).symm)

end Petersen.MetricFamily
