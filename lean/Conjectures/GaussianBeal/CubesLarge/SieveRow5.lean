import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j5 : List Task := [
  (559,56177679456309705914319734253,32186544913878828627334791191)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok5 : j5.all run = true := by decide +kernel

end CubesLarge.Scan
