import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j29 : List Task := [
  (470,15181437918628703217588485438516564347181877091794564859298789204999),
  (459,468000629191300978030919253734719753874633725837600),
  (428,8205),
  (942,9225),
  (1957,256)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok29 : j29.all run = true := by decide +kernel

end G4S.Scan
