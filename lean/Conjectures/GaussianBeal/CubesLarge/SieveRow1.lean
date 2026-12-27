import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j1 : List Task := [
  (551,164609308325337,0),
  (552,6005007842903445,0),
  (553,458344090419693081,450361474571567126)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1 : j1.all run = true := by decide +kernel

end CubesLarge.Scan
