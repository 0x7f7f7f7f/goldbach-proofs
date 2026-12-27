import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j13 : List Task := [
  (1794,1799032676947368869888,0),
  (1795,491234728647549104064299008,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok13 : j13.all run = true := by decide +kernel

end CubesEleven.Scan
