import Petersen.CertificateRiemannSeries

/-! # The genuine second angular curvature coefficient -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
private theorem angularPrincipal_two {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    principalSecond ax c s 0 2 0 2 =
      ddJet (prescribedAxis ax c s) 0 2 0 2 -
      (ddJet (prescribedAxis ax c s) 0 0 2 2 + ddJet (prescribedAxis ax c s) 2 2 0 0)/2 := by
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  have hden : 4-c*c = z+3 := by nlinarith only [h.cos_sq]
  cases ax <;> simp [principalSecond,ddJet,Axis.channel,assembledSecond,verticalPair,liftedRow,
    verticalInverse,liftJet,roundInv₂,iVert,iBase,momenta,firstTensor,prescribedAxis,sphere,basisDir,
    cross3,dot3,axisCorrection,scalar,reciprocal,
    (show ∀ v w : Jet₂, v+w=v.add w from fun _ _=>rfl),
    (show ∀ v w : Jet₂, v*w=v.mul w from fun _ _=>rfl),
    (show ∀ v w : Jet₂, v-w=v.sub w from fun _ _=>rfl),add,sub,mul,hden] <;>
    field_simp [h3] <;> grind only [h.sin_sq,h.cos_sq]

theorem rayRiemann_raw_two {c s z : ℝ} (h : GenericAngle c s z) (ax : Axis) :
    PowerSeries.coeff 2 (rayRiemannSeries h ax 0 2 0 2)=rawAxis ax c s := by
  have g00 (b) : gamma c s 0 0 b = 0 := gamma_angular h 0 0 b
  have g02 (b) : gamma c s 0 2 b = 0 := gamma_angular h 0 1 b
  have g20 (b) : gamma c s 2 0 b = 0 := gamma_angular h 1 0 b
  have g22 (b) : gamma c s 2 2 b = 0 := gamma_angular h 1 1 b
  rw [rayRiemann_coeff_two]
  simp only [riemannSecond,rawAxis,g00,g02,g20,g22,angularPrincipal_two h,axisUpper_quadratic h,
    zero_mul,mul_zero,sub_zero,add_zero,zero_add,ddJet]

end Petersen.Certificate.BackgroundJets
