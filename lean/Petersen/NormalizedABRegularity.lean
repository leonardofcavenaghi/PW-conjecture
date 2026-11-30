import Petersen.NormalizedABSchur

/-! # Regularity of the angular two-channel test at every positive Cheeger time -/

noncomputable section
namespace Petersen.Antipodal
open Background Perturbation MetricFamily Matrix
open scoped ContDiff Manifold Matrix Topology
open Filter
local notation "T" => Background.Total

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M H : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
local notation "Smooth" => SmoothFn I

private theorem rotation_smooth {P : M → T} {w : M → Vec} (hp : Smooth P) (hw : Smooth w) :
    Smooth (fun x=>rotation (P x) (w x)) := (Cheeger.rotationL.contMDiff.comp hp).clm_apply hw
private theorem fst_smooth {P : M → T} (hp : Smooth P) : Smooth (fun x=>(P x).1) :=
  (ContinuousLinearMap.fst ℝ Vec Vec).contMDiff.comp hp
private theorem snd_smooth {P : M → T} (hp : Smooth P) : Smooth (fun x=>(P x).2) :=
  (ContinuousLinearMap.snd ℝ Vec Vec).contMDiff.comp hp
private theorem J_smooth {P : M → T} {w : M → Vec} (hp : Smooth P) (hw : Smooth w) :
    Smooth (fun x=>J (P x) (w x)) := (smooth_cross hw (fst_smooth hp)).prodMk_space (smooth_cross hw (snd_smooth hp)).neg
private theorem V_smooth {P : M → T} {w : M → Vec} (hp : Smooth P) (hw : Smooth w) :
    Smooth (fun x=>V (P x) (w x)) := contMDiff_const.prodMk_space (smooth_cross hw (snd_smooth hp))

private theorem sum_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : M → F} (hf : Smooth f) (hg : Smooth g) : Smooth (fun m=>f m+g m) := hf.add hg
private theorem diff_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : M → F} (hf : Smooth f) (hg : Smooth g) : Smooth (fun m=>f m-g m) := hf.sub hg
private theorem prod_smooth {f g : M → ℝ} (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun m=>f m*g m) := hf.mul hg

set_option maxHeartbeats 1000000 in
theorem independent_axes_smooth {P X Y : M → T} {S : M → ℝ} {t : ℝ} (ht : 0<t)
    {u v : M → Vec} (A B : ℝ) (hp : Smooth P) (hS : Smooth S) (hu : Smooth u) (hv : Smooth v) (hX : Smooth X) (hY : Smooth Y) :
    Smooth (fun x=>metric (P x) ht (X x) (Y x)+S x*(A*tensorAWith (P x) ht (u x) (X x) (Y x)+
      B*tensorBWith (P x) ht (v x) (X x) (Y x))) := by
  simp only [tensorAWith,tensorBWith,sym_apply,flat,LinearMap.coe_mk,AddHom.coe_mk,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,nsmul_eq_mul,div_eq_mul_inv]
  repeat' first
    | assumption | exact contMDiff_const
    | with_reducible apply smooth_metric | with_reducible apply rotation_smooth
    | with_reducible apply J_smooth | with_reducible apply V_smooth
    | with_reducible apply smooth_dot | with_reducible apply fst_smooth | with_reducible apply snd_smooth
    | with_reducible apply sum_smooth | with_reducible apply diff_smooth | with_reducible apply prod_smooth

theorem prescribedAB_smooth {P X Y : M → T} {S : M → ℝ} {t : ℝ} (ht : 0<t) (w : Vec) (A B : ℝ)
    (hp : Smooth P) (hS : Smooth S) (hX : Smooth X) (hY : Smooth Y) :
    Smooth (fun x=>prescribedAB (P x) ht w A B (S x) (X x) (Y x)) :=
  independent_axes_smooth ht A B hp hS contMDiff_const contMDiff_const hX hY

theorem projection_smooth {n v : M → Vec} (hn : Smooth n) (hv : Smooth v) :
    Smooth (fun x=>tangentProjection (n x) (v x)) := hv.sub ((smooth_dot hn hv).smul hn)

theorem abMixed_smooth {P : M → T} {S : M → ℝ} {t : ℝ} (ht : 0<t) (w : Vec) (A B : ℝ)
    (hp : Smooth P) (hS : Smooth S) (i j : Fin 3) : Smooth (fun x=>abMixed (P x) ht w A B (S x) i j) := by
  simp_rw [← pair_single (abMixed _ ht w A B _) i j,mixed_apply]
  exact prescribedAB_smooth ht w A B hp hS contMDiff_const
    (contMDiff_const.prodMk_space (projection_smooth (snd_smooth hp) contMDiff_const))

theorem abVertical_smooth {P : M → T} {S : M → ℝ} {t : ℝ} (ht : 0<t) (w : Vec) (A B : ℝ)
    (hp : Smooth P) (hS : Smooth S) (i j : Fin 3) : Smooth (fun x=>abVertical (P x) ht w A B (S x) i j) := by
  simp_rw [← pair_single (abVertical _ ht w A B _) i j,vertical_apply]
  have hV (i : Fin 3) : Smooth (fun x=>(0,tangentProjection (P x).2 (Pi.single i 1)):M → T) :=
    contMDiff_const.prodMk_space (projection_smooth (snd_smooth hp) contMDiff_const)
  exact (prescribedAB_smooth ht w A B hp hS (hV _) (hV _)).add
    ((smooth_dot (snd_smooth hp) contMDiff_const).mul (smooth_dot (snd_smooth hp) contMDiff_const))

theorem abForm_smoothAt {P : M → T} {S : M → ℝ} {t : ℝ} (ht : 0<t) (w : Vec) (A B : ℝ)
    (hp : Smooth P) (hS : Smooth S) (x : M) (hdet : (abVertical (P x) ht w A B (S x)).det≠0) :
    ContMDiffAt I 𝓘(ℝ, T →L[ℝ] T →L[ℝ] ℝ) ∞ (fun m=>abForm (P m) ht w A B (S m)) x :=
  schurForm_smoothAt (A:=fun _=>abBase t) (B:=fun m=>abMixed (P m) ht w A B (S m))
    (C:=fun m=>abVertical (P m) ht w A B (S m)) (fun _ _=>contMDiff_const) (abMixed_smooth ht w A B hp hS) (abVertical_smooth ht w A B hp hS) x hdet
end

theorem eventually_ab_det {t : ℝ} (ht : 0<t) (p : Petersen.Total) (w : Vec) (A B : ℝ) :
    ∀ᶠ q in 𝓝 (0:ℝ),(abVertical (Cheeger.ambientPoint p) ht w A B q).det≠0 := by
  have hc : Continuous (fun q : ℝ => (abVertical (Cheeger.ambientPoint p) ht w A B q).det) := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j=>(abVertical_smooth (I:=𝓘(ℝ)) ht w A B contMDiff_const contMDiff_id i j).continuous
  exact hc.continuousAt.eventually_ne (abVertical_zero ht p w A B).ne_zero

end Petersen.Antipodal
