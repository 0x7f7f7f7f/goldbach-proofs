import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j17 : List Task := [
  (493,509404526250037843042694596998739825898447497017670343152545912661586772256),
  (450,19948814682849169823275639245288514568),
  (940,10493963),
  (1448,8200),
  (937,288)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok17 : j17.all run = true := by decide +kernel

end G4S.Scan
