import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j17 : List Task := [
  (572,28905219804302421286937781653,0),
  (573,7666348489012031160157654,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok17 : j17.all run = true := by decide +kernel

end CubesLarge.Scan
