import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j2 : List Task := [
  (486,15931846573209464784111626985777957120041915321138730143324326804363055738458718697694221),
  (609,479975986039932420416),
  (433,309539930368),
  (426,11),
  (1616,9)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2 : j2.all run = true := by decide +kernel

end G4S.Scan
