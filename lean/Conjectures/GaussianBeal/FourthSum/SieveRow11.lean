import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j11 : List Task := [
  (489,486379171226512486422149283701524634696082694730667772388226643379677301509156274496),
  (448,11694087938246631474674778585964553),
  (618,10746863628),
  (3996,10)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok11 : j11.all run = true := by decide +kernel

end G4S.Scan
