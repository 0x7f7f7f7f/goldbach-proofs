import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j28 : List Task := [
  (744,7139497684608471,0),
  (745,474682765595727321,378304292850499605),
  (746,6853899555792350,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28 : j28.all run = true := by decide +kernel

end CubesLarge.Scan
