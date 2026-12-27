import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j31 : List Task := [
  (465,502757048694625953437530164898158809426141015610672527212832),
  (460,14976021562764483037849941036038248541269564639421447),
  (429,295328),
  (1106,13),
  (1107,288)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok31 : j31.all run = true := by decide +kernel

end G4S.Scan
