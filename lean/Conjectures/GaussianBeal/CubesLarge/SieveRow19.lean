import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j19 : List Task := [
  (612,761636269,0),
  (613,25138136471,0),
  (614,1878401058262,2199029284896),
  (615,89498920777175,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok19 : j19.all run = true := by decide +kernel

end CubesLarge.Scan
