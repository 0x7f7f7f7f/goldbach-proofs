import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j70 : List Task := [
  (4608,7443993,40041019102709469746665480599131725239394234842264093865360311572)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok70 : j70.all run = true := by decide +kernel

end CubesEleven.Scan
