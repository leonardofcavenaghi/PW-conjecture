import Petersen.GaugeComparisonJets
import Petersen.ReducedJets

/-! # Commuting deformation derivatives with spatial ray derivatives at the center -/

noncomputable section
namespace Petersen.Certificate.RayDerivatives
open Filter Topology
open scoped ContDiff

abbrev RaySpace := ℝ × ℝ
abbrev Fn := RaySpace → ℝ

def dx (F : Fn) (p : RaySpace) := deriv (fun t => F (t,p.2)) p.1
def dy (F : Fn) (p : RaySpace) := deriv (fun q => F (p.1,q)) p.2
def D (a : RaySpace) (F : Fn) (p : RaySpace) := fderiv ℝ F p a

private theorem dx_eq_D {F : Fn} {p : RaySpace} (hf : DifferentiableAt ℝ F p) :
    dx F p = D (1,0) F p := by
  let d := (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.1 d).deriv

private theorem dy_eq_D {F : Fn} {p : RaySpace} (hf : DifferentiableAt ℝ F p) :
    dy F p = D (0,1) F p := by
  let d := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2 d).deriv

private theorem dx_congr {F G : Fn} {p : RaySpace} (h : F =ᶠ[𝓝 p] G) : dx F =ᶠ[𝓝 p] dx G := by
  filter_upwards [h.eventuallyEq_nhds] with x hx
  apply Filter.EventuallyEq.deriv_eq
  exact hx.comp_tendsto (continuousAt_id.prodMk continuousAt_const)

private theorem dy_congr {F G : Fn} {p : RaySpace} (h : F =ᶠ[𝓝 p] G) : dy F =ᶠ[𝓝 p] dy G := by
  filter_upwards [h.eventuallyEq_nhds] with x hx
  apply Filter.EventuallyEq.deriv_eq
  exact hx.comp_tendsto (continuousAt_const.prodMk continuousAt_id)

private theorem dx_eventual {F : Fn} {p : RaySpace} (hf : ContDiffAt ℝ 1 F p) :
    dx F =ᶠ[𝓝 p] D (1,0) F :=
  (hf.eventually (by simp)).mono fun _ h=>dx_eq_D (h.differentiableAt (by norm_num))

private theorem dy_eventual {F : Fn} {p : RaySpace} (hf : ContDiffAt ℝ 1 F p) :
    dy F =ᶠ[𝓝 p] D (0,1) F :=
  (hf.eventually (by simp)).mono fun _ h=>dy_eq_D (h.differentiableAt (by norm_num))

private theorem D_smooth {F : Fn} {p : RaySpace} {n : ℕ∞ω} (hf : ContDiffAt ℝ (n+1) F p) (a : RaySpace) :
    ContDiffAt ℝ n (D a F) p :=
  (hf.fderiv_right (m:=n) (le_refl _)).clm_apply contDiffAt_const

private theorem dx_smooth {F : Fn} {p : RaySpace} (hf : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (dx F) p :=
  (D_smooth (n:=∞) (by simpa using hf) _).congr_of_eventuallyEq (dx_eventual (hf.of_le (by norm_cast)))

private theorem dy_smooth {F : Fn} {p : RaySpace} (hf : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (dy F) p :=
  (D_smooth (n:=∞) (by simpa using hf) _).congr_of_eventuallyEq (dy_eventual (hf.of_le (by norm_cast)))

private theorem DD {F : Fn} {p : RaySpace} (hf : ContDiffAt ℝ 2 F p) (a b : RaySpace) :
    D a (D b F) p = fderiv ℝ (fderiv ℝ F) p a b := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ F) p := hf.fderiv_right (m:=1) (by norm_num)
  exact congrArg (fun g : RaySpace →L[ℝ] ℝ => g a) <|
    ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp p (h.differentiableAt (by norm_num)).hasFDerivAt).fderiv

private theorem commute {F : Fn} {p : RaySpace} (hf : ContDiffAt ℝ ∞ F p) :
    dx (dy F) =ᶠ[𝓝 p] dy (dx F) := by
  have htwo : ContDiffAt ℝ 2 F p := hf.of_le (by norm_cast)
  filter_upwards [htwo.eventually (by simp)] with q h
  have ho : ContDiffAt ℝ 1 F q := h.of_le (by norm_num)
  have hy : ContDiffAt ℝ 1 (D (0,1) F) q := D_smooth (n:=1) (by simpa using h) _
  have hx : ContDiffAt ℝ 1 (D (1,0) F) q := D_smooth (n:=1) (by simpa using h) _
  rw [(dx_congr (dy_eventual ho)).self_of_nhds,(dy_congr (dx_eventual ho)).self_of_nhds,
    dx_eq_D (hy.differentiableAt (by norm_num)),dy_eq_D (hx.differentiableAt (by norm_num)),DD h,DD h]
  exact h.isSymmSndFDerivAt (by norm_num) _ _

private theorem iterate_dy_smooth {F : Fn} {p : RaySpace} (hf : ContDiffAt ℝ ∞ F p) (m : ℕ) :
    ContDiffAt ℝ ∞ (dy^[m] F) p := by
  induction m with
  | zero => exact hf
  | succ m ih => rw [Function.iterate_succ_apply']; exact dy_smooth ih

private theorem commute_one {F : Fn} {p : RaySpace} (hf : ContDiffAt ℝ ∞ F p) (m : ℕ) :
    dx (dy^[m] F) =ᶠ[𝓝 p] dy^[m] (dx F) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply']
    exact (commute (iterate_dy_smooth hf m)).trans (dy_congr ih)

private theorem commute_many {F : Fn} {p : RaySpace} (hf : ContDiffAt ℝ ∞ F p) (n m : ℕ) :
    dx^[n] (dy^[m] F) =ᶠ[𝓝 p] dy^[m] (dx^[n] F) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    have he := commute_one hf m
    have hc : ∀ (k : ℕ), dx^[k] (dx (dy^[m] F)) =ᶠ[𝓝 p] dx^[k] (dy^[m] (dx F)) := by
      intro k; induction k with
      | zero => exact he
      | succ k hk => simp only [Function.iterate_succ_apply']; exact dx_congr hk
    exact (hc n).trans (ih (dx_smooth hf))

private theorem iterate_dx_apply (F : Fn) (n : ℕ) (p : RaySpace) :
    (dx^[n] F) p = iteratedDeriv n (fun t=>F (t,p.2)) p.1 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply',dx,ih,iteratedDeriv_succ]

private theorem iterate_dy_apply (F : Fn) (n : ℕ) (p : RaySpace) :
    (dy^[n] F) p = iteratedDeriv n (fun q=>F (p.1,q)) p.2 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply',dy,ih,iteratedDeriv_succ]

/-- Factorial-normalized Taylor coefficients in the spatial ray parameter
and the deformation parameter can be calculated in either order. -/
theorem mixed_derivatives {F : Fn} {t q : ℝ} (hf : ContDiffAt ℝ ∞ F (t,q)) (n m : ℕ) :
    iteratedDeriv n (fun x=> iteratedDeriv m (fun y=>F (x,y)) q) t =
      iteratedDeriv m (fun y=>iteratedDeriv n (fun x=>F (x,y)) t) q := by
  simpa only [iterate_dx_apply,iterate_dy_apply] using (commute_many hf n m).self_of_nhds

theorem spatial_smooth {F : Fn} {t q : ℝ} (hf : ContDiffAt ℝ ∞ F (t,q)) (n : ℕ) :
    ContDiffAt ℝ ∞ (fun y=>iteratedDeriv n (fun x=>F (x,y)) t) q := by
  have H : ContDiffAt ℝ ∞ (dx^[n] F) (t,q) := by
    induction n with
    | zero => exact hf
    | succ n ih => rw [Function.iterate_succ_apply']; exact dx_smooth ih
  have he (y : ℝ) := iterate_dx_apply F n (t,y)
  simp only [← he]
  exact H.comp (f:=fun y => (t,y)) q (contDiffAt_const.prodMk contDiffAt_id)

end Petersen.Certificate.RayDerivatives
