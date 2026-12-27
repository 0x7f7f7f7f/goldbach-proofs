import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j15 : List Task := [
  (478,16692169283008306466314130613419731368004597090061994814769322095163763117269001),
  (612,10893330424849003145340941),
  (439,332438027028475937184)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok15 : j15.all run = true := by decide +kernel

end G4S.Scan
