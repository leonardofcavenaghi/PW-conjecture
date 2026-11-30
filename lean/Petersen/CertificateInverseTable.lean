import Petersen.CertificateCubicJets

noncomputable section
namespace Petersen.Certificate.BackgroundJets

/-- First inverse-metric coefficients in the two axis tests. -/
def invOne (ax : Axis) (c s _z : ℝ) : Fin 4 → Vec := match ax with
  | .x => ![![-1, 0, -1, 0],
      ![0, 0, 0, 0],
      ![-1, 0, -1, -s/2],
      ![0, 0, -s/2, 0]]
  | .y => ![![-1, 0, -1, 0],
      ![0, 0, 1/2, 0],
      ![-1, 1/2, -1, c/2],
      ![0, 0, c/2, 0]]

end Petersen.Certificate.BackgroundJets
