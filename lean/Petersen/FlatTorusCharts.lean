import Petersen.TiltPhaseCoordinates
import Petersen.FlatLocus
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # The projective axis and smooth fiber coordinates for the zero-plane tori -/

noncomputable section
open Matrix
open scoped Matrix ContDiff
namespace Petersen.FlatLocus
open Background

private theorem axis_ne_zero (q : Flag) : axis q ≠ 0 := by
  intro h
  have hz := (equatorial q).axis_unit
  rw [h,zero_dotProduct] at hz
  norm_num at hz

/-- The projective axis map β in Lemma 2.2 is well-defined on actual
unoriented flat planes, including both diagonals. -/
def axisLine : Z → Projectivization ℝ Vec :=
  Quotient.lift (fun q => Projectivization.mk ℝ (axis q) (axis_ne_zero q)) (by
    intro q r h
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    obtain he | he := (samePlane_iff.mp h).2
    · exact ⟨1,by simpa only [one_smul] using he.symm⟩
    · exact ⟨-1,by simpa only [neg_one_smul] using he.symm⟩)

@[simp] theorem axisLine_submodule (q : Flag) :
    (axisLine ⟦q⟧).submodule=Submodule.span ℝ {axis q} := rfl

end Petersen.FlatLocus

namespace Petersen.MixedHalfTurn
open Background AngularVariation Background.LatitudeSlice
local notation "Frame" => Background.LatitudeSlice.Axes

/-- The phase circle in Cartesian coordinates and its meridian-equator copy
in a unit ambient axis. -/
abbrev PhaseCircle := {z : Angle // z.1^2+z.2^2=1}
abbrev Equator (b : Vec) := {p : Vec // lengthSq p=1 ∧ p ⬝ᵥ b=0}

private def basisFrame (q : Angle) : Frame := tiltedAxes q 0

private theorem basis_p (q : Angle) : (basisFrame q).p=east q := by
  simp [basisFrame,tiltedAxes,points,AngularChart.circle]

/-- The inverse phase-coordinate map sends Cartesian circle coordinates to
the great circle normal to the tilted axis. -/
def phaseVector (q x : Angle) : Vec := x.1 • east q+x.2 • (axis q ⨯₃ east q)

private theorem phaseVector_linear (q x : Angle) :
    phaseVector q x=(basisFrame q).linear ![x.1,x.2,0] := by
  simp [phaseVector,Axes.linear,Axes.a,basis_p,show (basisFrame q).b=axis q from rfl]

theorem phaseVector_smooth : ContDiff ℝ ∞ (fun z : Angle × Angle => phaseVector z.1 z.2) := by
  have he := east_smooth.comp (contDiff_fst (E:=Angle) (F:=Angle))
  have hb := axis_smooth.comp (contDiff_fst (E:=Angle) (F:=Angle))
  have hcross := ((crossProduct : Vec →ₗ[ℝ] Vec →ₗ[ℝ] Vec).toContinuousBilinearMap.contDiff.comp hb).clm_apply he
  exact (contDiff_snd.fst.smul he).add (contDiff_snd.snd.smul hcross)

theorem phasesXY_smooth : ContDiff ℝ ∞ (fun z : Angle × Vec => phasesXY z.1 z.2) := by
  have he := east_smooth.comp (contDiff_fst (E:=Angle) (F:=Vec))
  have hb := axis_smooth.comp (contDiff_fst (E:=Angle) (F:=Vec))
  have hcross := ((crossProduct : Vec →ₗ[ℝ] Vec →ₗ[ℝ] Vec).toContinuousBilinearMap.contDiff.comp hb).clm_apply he
  exact ((Cheeger.dotB.contDiff.comp contDiff_snd).clm_apply he).prodMk
    ((Cheeger.dotB.contDiff.comp contDiff_snd).clm_apply hcross)

private theorem phasesXY_phaseVector (q x : Angle) : phasesXY q (phaseVector q x)=x := by
  let F := basisFrame q
  have hx (v : Vec) : F.linear v ⬝ᵥ F.p=v 0 := by rw [←F.linear_p,F.preserves_dot]; simp [dotProduct,Fin.sum_univ_three]
  have hy (v : Vec) : F.linear v ⬝ᵥ F.a=v 1 := by rw [←F.linear_a,F.preserves_dot]; simp [dotProduct,Fin.sum_univ_three]
  rw [phaseVector_linear]
  exact Prod.ext (by simpa only [phasesXY,←basis_p q] using hx ![x.1,x.2,0])
    (by simpa only [F,Axes.a,basis_p,show (basisFrame q).b=axis q from rfl] using hy ![x.1,x.2,0])

private theorem phaseVector_mem (q : Angle) (x : PhaseCircle) : phaseVector q x∈{p : Vec | lengthSq p=1 ∧ p ⬝ᵥ axis q=0} := by
  let F := basisFrame q
  rw [phaseVector_linear]
  have hb : F.linear ![0,0,1]=axis q := F.linear_b
  constructor
  · change F.linear ![x.val.1,x.val.2,0] ⬝ᵥ F.linear ![x.val.1,x.val.2,0]=1
    rw [F.preserves_dot]
    simpa [pow_two] using x.property
  · change F.linear ![x.val.1,x.val.2,0] ⬝ᵥ axis q=0
    rw [←hb,F.preserves_dot]
    simp

/-- Fiberwise circle coordinates are mutually inverse on the whole circle,
not just on a longitude interval. Both ambient formulas above are jointly
smooth in the two axis coordinates and the fiber variables. -/
def equatorPhaseEquiv (q : Angle) : Equator (axis q) ≃ PhaseCircle where
  toFun p := ⟨phasesXY q p,(phases_recover q p p.property.1 p.property.2).1⟩
  invFun x := ⟨phaseVector q x,phaseVector_mem q x⟩
  left_inv p := Subtype.ext (phases_recover q p p.property.1 p.property.2).2
  right_inv x := Subtype.ext (phasesXY_phaseVector q x)

/-- The Cartesian circle of phase coordinates is the standard complex unit circle. -/
def phaseCircleHomeomorph : PhaseCircle ≃ₜ Circle where
  toFun x := ⟨⟨x.val.1,x.val.2⟩,by
    apply mem_sphere_zero_iff_norm.mpr
    have h := Complex.sq_norm (⟨x.val.1,x.val.2⟩ : ℂ)
    rw [Complex.normSq_mk] at h
    nlinarith only [h,x.property,norm_nonneg (⟨x.val.1,x.val.2⟩ : ℂ)]⟩
  invFun u := ⟨((u:ℂ).re,(u:ℂ).im),by
    have h := Complex.sq_norm (u:ℂ)
    rw [Circle.norm_coe,one_pow,Complex.normSq_apply] at h
    nlinarith only [h]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
  continuous_invFun := by fun_prop

def equatorPhaseHomeomorph (q : Angle) : Equator (axis q) ≃ₜ Circle :=
  Homeomorph.trans
    { toEquiv := equatorPhaseEquiv q
      continuous_toFun := ((phasesXY_smooth.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)
      continuous_invFun := ((phaseVector_smooth.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _) }
    phaseCircleHomeomorph

/-- In local axis coordinates the entire flat fiber is a product of two
circles. The same coordinates cover coincident and antipodal sphere points. -/
def flatTorusHomeomorph (q : Angle) :
    Equator (axis q) × Equator (axis q) ≃ₜ Circle × Circle :=
  (equatorPhaseHomeomorph q).prodCongr (equatorPhaseHomeomorph q)

/-- Changing the fixed orthonormal frame transports the equator and all its
circle coordinates to an arbitrary central direction. -/
def rotateEquator (F : Frame) (b : Vec) : Equator b ≃ₜ Equator (F.linear b) := by
  let L := (LinearEquiv.ofBijective F.linear F.linear_bijective).toContinuousLinearEquiv
  have hr (x : Vec) : F.linear (L.symm x)=x := L.apply_symm_apply x
  exact {
    toFun := fun x => ⟨F.linear x,⟨(F.preserves_dot _ _).trans x.property.1,
      (F.preserves_dot _ _).trans x.property.2⟩⟩
    invFun := fun x => ⟨L.symm x,⟨by
      change L.symm x.val ⬝ᵥ L.symm x.val=1
      rw [←F.preserves_dot,hr]; exact x.property.1,by
      rw [←F.preserves_dot,hr]; exact x.property.2⟩⟩
    left_inv := fun x => Subtype.ext (L.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (hr x.val)
    continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- The rotated family trivializes each full fiber over its oriented axis
chart. At the chart center the physical normal is the arbitrary axis F.b. -/
def rotatedFlatTorusHomeomorph (F : Frame) (q : Angle) :
    Equator (F.linear (axis q)) × Equator (F.linear (axis q)) ≃ₜ Circle × Circle :=
  let e := (rotateEquator F (axis q)).symm
  (e.prodCongr e).trans (flatTorusHomeomorph q)

end Petersen.MixedHalfTurn
