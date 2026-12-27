import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j3 : List Task := [
  (483,684366359780972614965857431074807797930251596589830161391010154731306687946599768064256),
  (443,348548720840159314076565760),
  (435,317003248566560)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok3 : j3.all run = true := by decide +kernel

end G4S.Scan
