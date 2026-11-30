import Petersen.TorusExtension
import Petersen.TorusFourierCoefficients
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # The correcting equation on the equatorial torus

Lemma 7.1 for smooth functions on the product of two unit circles. Its
differential operator and mean are evaluated in the manuscript's angular
coordinates. Periodic solutions descend smoothly using local branches of
longitude; the resulting global correction uses the linear extension.
-/

noncomputable section
open Manifold
open scoped ContDiff

namespace Petersen.TorusExtension

/-- The angular covering map with each period equal to 2π. -/
def angles (x : ℝ × ℝ) : Torus := (Circle.exp x.1, Circle.exp x.2)

private theorem angles_smooth : ContMDiff 𝓘(ℝ,ℝ × ℝ) torusModel ∞ angles :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
    (contMDiff_circleExp.comp contDiff_snd.contMDiff)

private theorem angles_onto : Function.Surjective angles :=
  fun q => ⟨((q.1:ℂ).arg,(q.2:ℂ).arg), Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩

private def descend (f : ℝ × ℝ → ℝ) (q : Torus) : ℝ := f ((q.1:ℂ).arg,(q.2:ℂ).arg)

private theorem descend_angles (f : ℝ × ℝ → ℝ)
    (hx : ∀ y, Function.Periodic (fun x => f (x,y)) Fourier.period)
    (hy : ∀ x, Function.Periodic (fun y => f (x,y)) Fourier.period) :
    descend f ∘ angles = f := by
  funext ⟨x,y⟩
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp x))
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp y))
  unfold descend angles Function.comp
  simp only [hm,hn]
  exact ((hx _).int_mul m x).trans ((hy x).int_mul n y)

private def longitude (u v : Circle) : ℝ :=
  (u : ℂ).arg + ((u⁻¹ * v : Circle):ℂ).arg

private theorem exp_longitude (u v : Circle) : Circle.exp (longitude u v) = v := by
  rw [longitude,Circle.exp_add,Circle.exp_arg,Circle.exp_arg,mul_inv_cancel_left]

private theorem longitude_smooth_at (u : Circle) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ (longitude u) u := by
  letI := finrank_real_complex_fact'
  have h : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun v : Circle => ((u⁻¹*v : Circle):ℂ)) :=
    contMDiff_coe_sphere.comp (contMDiff_mul_left (a := u⁻¹))
  have hlog : ContDiffAt ℝ ∞ Complex.log (((u⁻¹*u:Circle):ℂ)) :=
    (Complex.contDiffAt_log (by simp)).restrict_scalars ℝ
  have him := (Complex.imCLM.contDiff.contDiffAt.comp _ hlog).contMDiffAt.comp u h.contMDiffAt
  have harg : ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ (fun v : Circle => ((u⁻¹*v : Circle):ℂ).arg) u := by
    simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using him
  exact contMDiffAt_const.add harg

private theorem descend_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hx : ∀ y, Function.Periodic (fun x => f (x,y)) Fourier.period)
    (hy : ∀ x, Function.Periodic (fun y => f (x,y)) Fourier.period) :
    ContMDiff torusModel 𝓘(ℝ) ∞ (descend f) := by
  intro q
  let L (v : Torus) := (longitude q.1 v.1,longitude q.2 v.2)
  have heq : descend f = f ∘ L := by
    funext v
    have h : angles (L v) = v := Prod.ext (exp_longitude _ _) (exp_longitude _ _)
    exact (congrArg (descend f) h).symm.trans (congrFun (descend_angles f hx hy) _)
  rw [heq]
  exact hf.contMDiff.contMDiffAt.comp q
    (((longitude_smooth_at q.1).comp q contMDiffAt_fst).prodMk_space
      ((longitude_smooth_at q.2).comp q contMDiffAt_snd))

/-- A smooth doubly periodic function descends uniquely along the angular covering. -/
theorem existsUnique_descent {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hx : ∀ y, Function.Periodic (fun x => f (x,y)) Fourier.period)
    (hy : ∀ x, Function.Periodic (fun y => f (x,y)) Fourier.period) :
    ∃! g : Torus → ℝ, ContMDiff torusModel 𝓘(ℝ) ∞ g ∧ g ∘ angles = f := by
  exact ⟨descend f,⟨descend_smooth hf hx hy,descend_angles f hx hy⟩,
    fun g hg => angles_onto.injective_comp_right (hg.2.trans (descend_angles f hx hy).symm)⟩

private theorem periodic_lift (g : Torus → ℝ) :
    (∀ y, Function.Periodic (fun x => (g ∘ angles) (x,y)) Fourier.period) ∧
    (∀ x, Function.Periodic (fun y => (g ∘ angles) (x,y)) Fourier.period) := by
  constructor <;> intro x y <;> simp [Function.comp,angles,Circle.periodic_exp _]

/-- The unique smooth zero-mean real solution to the horizontal equation on the torus. -/
theorem existsUnique_torus_solution (N : ℕ) (hN : 0 < N) (g : Torus → ℝ)
    (hg : ContMDiff torusModel 𝓘(ℝ) ∞ g) (hm : Fourier.angularMean (g ∘ angles) = 0) :
    ∃! f : Torus → ℝ, ContMDiff torusModel 𝓘(ℝ) ∞ f ∧
      Fourier.angularMean (f ∘ angles) = 0 ∧
      Fourier.realCorrection (Fourier.parameter N) (f ∘ angles) = g ∘ angles := by
  obtain ⟨G,⟨hG,hx,hy,hGm,he⟩,hu⟩ := Fourier.existsUnique_real_solution N hN
    (hg.comp angles_smooth).contDiff (periodic_lift g).1 (periodic_lift g).2 hm
  have hr := descend_angles G hx hy
  refine ⟨descend G, ⟨descend_smooth hG hx hy, by rwa [hr], by rwa [hr]⟩, ?_⟩
  rintro f ⟨hf,hfm,hfe⟩
  have hfG := hu (f ∘ angles) ⟨(hf.comp angles_smooth).contDiff,
    (periodic_lift f).1, (periodic_lift f).2,hfm,hfe⟩
  exact angles_onto.injective_comp_right (hfG.trans hr.symm)

end Petersen.TorusExtension
