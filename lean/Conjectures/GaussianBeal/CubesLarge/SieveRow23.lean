import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j23 : List Task := [
  (623,28924864775029866428435883926,25996858884569390397722722324)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok23 : j23.all run = true := by decide +kernel

end CubesLarge.Scan
