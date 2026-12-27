import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j7 : List Task := [
  (562,7911988383523069849059824401475158,8112991076240702612461152645152793)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7 : j7.all run = true := by decide +kernel

end CubesLarge.Scan
