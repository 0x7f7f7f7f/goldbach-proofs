import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j13 : List Task := [
  (479,534149417001105703436388468736615756560874281227787162349088660434505004866666784),
  (506,10397281377839929102868234219036681),
  (604,11004790452235)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13 : j13.all run = true := by decide +kernel

end G4S.Scan
