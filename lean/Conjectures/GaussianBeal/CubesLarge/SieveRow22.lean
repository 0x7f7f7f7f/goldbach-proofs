import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j22 : List Task := [
  (621,7680144437817219152180503,0),
  (622,452262764390534761627084120,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok22 : j22.all run = true := by decide +kernel

end CubesLarge.Scan
