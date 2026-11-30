import Petersen.CertificateDiagonalMetricJets
import Petersen.CertificateRiemannPrincipal

/-! # Raw principal curvature of the normalized diagonal Schur deformations -/

noncomputable section
namespace Petersen.Certificate.BackgroundJets
open Jet₂

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 12000 in
theorem diagonal_principal_two {c s z : ℝ} (h : GenericAngle c s z) (a : DiagonalAxis) :
    principalJet (diagonalTwoJet a c s) 0 2 0 2= -(diagonalCorrection a.channel c s).quadratic := by
  have h3 : z+3 ≠ 0 := (add_pos h.pos (by norm_num)).ne'
  have hden : 4-c*c=z+3 := by nlinarith only [h.cos_sq]
  obtain ⟨g02,g22,_,_,g33⟩ := metricEntries h
  simp only [diagonalCorrection,g02,g22,g33]
  cases a <;> simp [principalJet,ddJet,diagonalTwoJet,DiagonalAxis.channel,verticalPair,liftedRow,
    verticalInverse,liftJet,roundInv₂,iVert,iBase,momenta,firstTensor,verticalJet,sphere,basisDir,
    cross3,dot3,axisCorrection,scalar,reciprocal,
    (show ∀ v w : Jet₂,v+w=v.add w from fun _ _=>rfl),(show ∀ v w : Jet₂,v*w=v.mul w from fun _ _=>rfl),
    (show ∀ v w : Jet₂,v-w=v.sub w from fun _ _=>rfl),add,sub,mul,hden] <;>
    field_simp [h3] <;> grind only [h.sin_sq,h.cos_sq]

end Petersen.Certificate.BackgroundJets
