import Petersen.CertificateBackground

/-! # Background Christoffel symbols on the angular torus -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

/-- All Christoffel symbols with a pair of angular indices vanish at the chart center. -/
theorem gamma_angular {c s z : ℝ} (h : GenericAngle c s z) (i j : Fin 2) (a : Fin 4) :
    gamma c s ⟨2*i.val,by omega⟩ ⟨2*j.val,by omega⟩ a = 0 := by
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    simp [gamma, dMetric, metricJet, sphere, basisDir, cross3, dot3, axisCorrection,
      scalar, reciprocal, (show ∀ v w : Jet₂, v+w=v.add w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v*w=v.mul w from fun _ _=>rfl),
      (show ∀ v w : Jet₂, v-w=v.sub w from fun _ _=>rfl), add, sub, mul, hden] <;>
      field_simp [h3] <;> grind only [h.sin_sq,h.cos_sq]

end Petersen.Certificate.BackgroundJets
