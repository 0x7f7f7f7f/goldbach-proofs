import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j31 : List Task := [
  (997,358975077,0),
  (998,103962,22),
  (1185,1496,0),
  (1186,136545,0),
  (1187,6645208,6029335),
  (1188,95642,0),
  (1313,1430,0),
  (1314,91542,0),
  (1315,99735,27),
  (1316,1494,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok31 : j31.all run = true := by decide +kernel

end CubesLarge.Scan
