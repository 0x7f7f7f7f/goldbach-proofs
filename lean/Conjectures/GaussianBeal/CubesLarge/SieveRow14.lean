import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j14 : List Task := [
  (569,547256679723701278373176601881449947,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14 : j14.all run = true := by decide +kernel

end CubesLarge.Scan
