import Petersen.AngularChartConnection

/-! # The angular parametrization is regular along the equatorial tori -/

noncomputable section
open Matrix Real Manifold Filter Topology
open scoped ContDiff Matrix
namespace Petersen.AngularChart
open Background FlatCoordinates
local notation "V" => Background.Vec
local notation "T" => Background.Total

theorem sphereParam_differential {p : T} {b : V} (hp : Equatorial p b) (x X : E₄) :
    Cheeger.ambientD (sphereParam hp x) (mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) x X) =
      fderiv ℝ (param p b) x X := by
  have he : Cheeger.ambientPoint ∘ sphereParam hp = param p b := funext (sphereParam_ambient hp)
  have hd : mfderiv 𝓘(ℝ,E₄) 𝓘(ℝ,T) (Cheeger.ambientPoint ∘ sphereParam hp) x =
      mfderiv 𝓘(ℝ,E₄) 𝓘(ℝ,T) (param p b) x := by rw [he]
  rw [mfderiv_comp x (Cheeger.ambientPoint_smooth.mdifferentiable (by simp) _)
    ((sphereParam_smooth hp).mdifferentiable (by simp) _),Cheeger.ambientD_eq,mfderiv_eq_fderiv] at hd
  exact congrArg (fun m : E₄ →L[ℝ] T => m X) hd

theorem actual_metric {p : T} {b : V} (hp : Equatorial p b) {t : ℝ} (ht : 0<t) (z X Y : E₄) :
    metricField p b t z X Y = (Cheeger.totalMetric ht).inner (sphereParam hp z)
      (mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) z X) (mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) z Y) := by
  rw [metricField_apply _ _ ht,Cheeger.totalMetric_inner,Cheeger.totalPair,sphereParam_ambient,
    sphereParam_differential,sphereParam_differential]

theorem latitude_differential (p : T) (b : V) (z u : E₂) :
    fderiv ℝ (param p b) (z,0) (0,u) = ((u 0) • b,(u 1) • b) := by
  have line : HasDerivAt (fun s : ℝ => (z,0) + s • ((0,u) : E₄)) (0,u) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const ((0,u):E₄)).const_add ((z,0):E₄)
  have h := ((param_smooth p b).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 line
  have hd (v : V) (i : Fin 2) :
      HasDerivAt (fun s : ℝ => sphereVector v b (z i) (s*u i)) (u i • b) 0 := by
    have he : HasDerivAt (fun s : ℝ => s*u i) (u i) 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const (u i)
    simpa [sphereVector,Function.comp_def] using
      ((((Real.hasDerivAt_cos (0*u i)).comp 0 he).smul_const (circle v b (z i))).add
        (((Real.hasDerivAt_sin (0*u i)).comp 0 he).smul_const b))
  have he : (param p b ∘ fun s : ℝ => (z,0) + s • ((0,u) : E₄)) =
      fun s => (sphereVector p.1 b (z 0) (s*u 0),sphereVector p.2 b (z 1) (s*u 1)) := by
    funext s
    simp [param,PiLp.smul_apply]
  have hc := (hd p.1 0).prodMk (hd p.2 1)
  rw [←he] at hc
  simpa using h.unique hc

private theorem independent {p b : V} (hp : p ⬝ᵥ p = 1) (hb : b ⬝ᵥ b = 1) (ho : p ⬝ᵥ b = 0)
    {u v : ℝ} (h : u • (b ⨯₃ p) + v • b = 0) : u = 0 ∧ v = 0 := by
  have hh : (b ⨯₃ p) ⬝ᵥ (b ⨯₃ p) = 1 := by rw [cross_dot_cross,hp,hb,ho,dotProduct_comm b,ho]; norm_num
  have hu := congrArg (fun y => (b ⨯₃ p) ⬝ᵥ y) h
  have hv := congrArg (fun y => b ⬝ᵥ y) h
  simp [dotProduct_add,dotProduct_smul,dotProduct_comm (b ⨯₃ p) b,hh,hb] at hu hv
  exact ⟨hu,hv⟩

/-- The sphere parametrization has invertible differential along its angular
coordinate plane. -/
theorem sphereParam_regular {p : T} {b : V} (hp : Equatorial p b) (z : E₂) :
    (mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) (z,0)).IsInvertible := by
  let D : E₄ →L[ℝ] E₄ := mfderiv 𝓘(ℝ,E₄) totalModel (sphereParam hp) (z,0)
  have hinj : Function.Injective D := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective D.toLinearMap)
    rw [Submodule.eq_bot_iff]
    rintro ⟨u,v⟩ hUV
    have h0 : D (u,v) = 0 := hUV
    have he := sphereParam_differential hp (z,0) (u,v)
    change Cheeger.ambientD _ (D (u,v)) = _ at he
    rw [h0] at he
    let AD : E₄ →L[ℝ] T := Cheeger.ambientD (sphereParam hp (z,0))
    have hzero := AD.map_zero.symm.trans he
    rw [show ((u,v) : E₄) = (u,0)+(0,v) by simp,map_add,
      angular_differential hp,latitude_differential] at hzero
    have h := equatorial_param hp z
    obtain ⟨a,b₀⟩ := independent h.first_unit h.axis_unit h.first_perp (congrArg Prod.fst hzero.symm)
    obtain ⟨c,d⟩ := independent h.second_unit h.axis_unit h.second_perp (congrArg Prod.snd hzero.symm)
    exact Prod.ext (by ext i; fin_cases i <;> assumption) (by ext i; fin_cases i <;> assumption)
  have hr : LinearMap.range D.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj)
  change D.IsInvertible
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj) hr,rfl⟩

end Petersen.AngularChart
