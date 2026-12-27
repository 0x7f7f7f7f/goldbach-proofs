import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j8 : List Task := [
  (563,464504683788095552321611920675005980,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok8 : j8.all run = true := by decide +kernel

end CubesLarge.Scan
