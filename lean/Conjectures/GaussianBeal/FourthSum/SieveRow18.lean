import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j18 : List Task := [
  (494,14148596874067444280497630782971309478125441779292280092468963538382102538),
  (454,11162636068449778795878341032761892231191560),
  (603,412652765440),
  (427,288)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18 : j18.all run = true := by decide +kernel

end G4S.Scan
