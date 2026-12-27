import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j29 : List Task := [
  (747,1742052087509,0),
  (748,444687835,6291478),
  (929,2665,0),
  (930,170601,0),
  (931,10918505,8126495),
  (932,342006377,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok29 : j29.all run = true := by decide +kernel

end CubesLarge.Scan
