import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j6 : List Task := [
  (1152,6129112,35258363469754754627483865983835680734836103812294152034944649173)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6 : j6.all run = true := by decide +kernel

end CubesEleven.Scan
