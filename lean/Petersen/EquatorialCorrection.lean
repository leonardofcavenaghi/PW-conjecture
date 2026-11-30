import Petersen.CubicReducedVariation
import Petersen.TorusCorrection
import Petersen.HorizontalAxisRotation

/-! # Physical longitudes for the cubic correction on the distinguished equator -/

noncomputable section
namespace Petersen.TorusExtension
open Manifold AngularChart AngularVariation Background Perturbation Filter Topology Matrix
open Real (sin cos)
open scoped ContDiff Matrix

/-- The point of the sphere product with the given equatorial longitudes. -/
def equatorPoint (x : Angle) : Petersen.Total :=
  (meridian (Circle.exp x.1) 0,meridian (Circle.exp x.2) 0)

private def unitXY (θ : ℝ) : Vec := ![cos θ,sin θ,0]

private theorem point_meridian (θ : ℝ) : Cheeger.point (meridian (Circle.exp θ) 0)=unitXY θ := by
  change ![cos 0*((Circle.exp θ):ℂ).re,cos 0*((Circle.exp θ):ℂ).im,sin 0]=_
  simp [Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,unitXY]

theorem equatorPoint_ambient (x : Angle) : Cheeger.ambientPoint (equatorPoint x)=
    (![cos x.1,sin x.1,0],![cos x.2,sin x.2,0]) :=
  Prod.ext (point_meridian _) (point_meridian _)

private theorem circle_unitXY (θ r ε : ℝ) (hε : ε=1 ∨ ε= -1) :
    circle (unitXY θ) (ε • ez) r=unitXY (θ+ε*r) := by
  rcases hε with rfl | rfl <;> ext i <;> fin_cases i <;>
    simp [circle,unitXY,ez,crossProduct,Real.cos_add,Real.sin_add] <;> ring

/-- The longitude chart centered at an equatorial point translates the
two physical angles simultaneously, with the sign fixed by its oriented axis. -/
theorem chart_equator {P : Background.Total} {b : Vec} (hb : Equatorial P b) (x : Angle)
    (hP : P=Cheeger.ambientPoint (equatorPoint x)) {ε : ℝ} (hε : ε=1 ∨ ε= -1) (haxis : b=ε • ez)
    (q : Angle) : sphereParam hb (angleInclude q)=equatorPoint (x+ε • q) := by
  apply Background.LatitudeSlice.ambientPoint_injective
  rw [sphereParam_ambient]
  have hP' : P=(unitXY x.1,unitXY x.2) := hP.trans (Prod.ext (point_meridian _) (point_meridian _))
  rw [hP',haxis]
  change (sphereVector (unitXY x.1) (ε • ez) q.1 0,sphereVector (unitXY x.2) (ε • ez) q.2 0)=
    (Cheeger.point (meridian (Circle.exp (x.1+ε*q.1)) 0),Cheeger.point (meridian (Circle.exp (x.2+ε*q.2)) 0))
  simp only [sphereVector,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero,point_meridian,circle_unitXY _ _ ε hε]

/-- Every point with vertical normal has a pair of physical longitudes. -/
theorem equator_longitudes {P : Background.Total} {b : Vec} (hb : Equatorial P b) {ε : ℝ}
    (hε : ε=1 ∨ ε= -1) (haxis : b=ε • ez) : ∃ x, P=Cheeger.ambientPoint (equatorPoint x) := by
  let p := sphereParam hb 0
  have hp : Cheeger.ambientPoint p=P := (sphereParam_ambient hb _).trans (DiagonalAxes.param_zero _ _)
  have hz (x : Vec) (hx : x ⬝ᵥ b=0) : x 2=0 := by
    rw [haxis] at hx
    rcases hε with rfl | rfl <;> simpa [ez,dotProduct,Fin.sum_univ_three] using hx
  have h₁ : p.1.val 2=0 := (congrArg (fun P : Background.Total => P.1 2) hp).trans (hz _ hb.first_perp)
  have h₂ : p.2.val 2=0 := (congrArg (fun P : Background.Total => P.2 2) hp).trans (hz _ hb.second_perp)
  have hm (a : Sphere₂) (ha : a.val 2=0) : a∈Set.range (fun u : Circle => meridian u 0) := by rwa [range_equator]
  obtain ⟨u,hu⟩ := hm _ h₁
  obtain ⟨v,hv⟩ := hm _ h₂
  refine ⟨((u:ℂ).arg,(v:ℂ).arg),hp.symm.trans (congrArg Cheeger.ambientPoint ?_)⟩
  simpa [equatorPoint,Circle.exp_arg] using (Prod.ext hu.symm hv.symm : p=(meridian u 0,meridian v 0))

/-- The second-order torus operator is invariant under reversal of both
longitude coordinates. Translation moves its evaluation to the physical point. -/
theorem correction_equator_chart (t : ℝ) (f : Angle → ℝ) (hf : ContDiff ℝ 2 f) (x : Angle) {ε : ℝ}
    (hε : ε=1 ∨ ε= -1) :
    Fourier.realCorrection t (fun q => f (x+ε • q)) 0=Fourier.realCorrection t f x := by
  let L : Angle →L[ℝ] Angle := ε • ContinuousLinearMap.id ℝ Angle
  let F (q : Angle) := f (x+q)
  have hF : ContDiff ℝ 2 F := hf.comp (contDiff_const.add contDiff_id)
  change Fourier.realCorrection t (F ∘ L) 0=_
  rw [Fourier.realCorrection,Fourier.realCorrection,L.iteratedFDeriv_comp_right hF _ (by simp),map_zero]
  dsimp only [F]
  rw [iteratedFDeriv_comp_add_left,add_zero]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,L,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousMultilinearMap.map_smul_univ,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rcases hε with rfl | rfl <;> simp

end Petersen.TorusExtension
