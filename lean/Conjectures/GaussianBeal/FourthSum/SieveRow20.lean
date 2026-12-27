import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j20 : List Task := [
  (497,527024759109557473131220046294497120910282256853775942882037104960),
  (503,411449141258833227013011702453160710778235715872),
  (2466,19),
  (936,10)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20 : j20.all run = true := by decide +kernel

end G4S.Scan
