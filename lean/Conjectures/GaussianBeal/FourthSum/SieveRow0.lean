import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j0 : List Task := [
  (485,573662839281432539353240976388843899240547564348084899848276891031704375901530758148587776),
  (608,11539360250604824589),
  (941,360736),
  (3146,11)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok0 : j0.all run = true := by decide +kernel

end G4S.Scan
