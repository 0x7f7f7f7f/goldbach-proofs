import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j14 : List Task := [
  (492,16302718587127339488696633236964979249208611975681377034676844813976495729674),
  (449,457328128579732310414661086490165536),
  (611,340379610265802498179360)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14 : j14.all run = true := by decide +kernel

end G4S.Scan
