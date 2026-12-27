import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j22 : List Task := [
  (468,14824017595574030683659843211983590446040310546672406372736313361),
  (453,566613091968416512535285212013258646749504),
  (607,360605007797911808)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok22 : j22.all run = true := by decide +kernel

end G4S.Scan
