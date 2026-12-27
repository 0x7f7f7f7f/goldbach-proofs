import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j18 : List Task := [
  (2048,6391385,0),
  (2049,102768232628224,0),
  (2050,1722903828846298005504,0),
  (2051,28944205865276074833009967104,0),
  (2052,1980704062856608439838598758400,0),
  (2176,6907355,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18 : j18.all run = true := by decide +kernel

end CubesEleven.Scan
