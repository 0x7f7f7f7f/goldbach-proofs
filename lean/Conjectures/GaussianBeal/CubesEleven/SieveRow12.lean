import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j12 : List Task := [
  (1664,6669974,0),
  (1665,115956986675200,0),
  (1666,1653710805646354415616,0),
  (1667,7059937891890119594475520,0),
  (1792,6928089,0),
  (1793,107503467626496,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok12 : j12.all run = true := by decide +kernel

end CubesEleven.Scan
