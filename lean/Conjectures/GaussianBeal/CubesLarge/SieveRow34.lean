import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j34 : List Task := [
  (4385,2145,0),
  (4449,1366,0),
  (4769,1495,0),
  (4833,1623,0),
  (5025,1885,0),
  (5217,1883,0),
  (5345,1687,0),
  (5537,22,0),
  (5729,27,0),
  (5793,25,0),
  (6113,25,0),
  (6177,23,0),
  (6305,24,0),
  (6369,31,0),
  (6753,25,0),
  (7137,23,0),
  (7265,20,0),
  (7329,23,0),
  (7457,24,0),
  (7649,23,0),
  (7713,29,0),
  (8033,29,0),
  (8225,22,0),
  (8417,25,0),
  (8609,25,0),
  (8673,21,0),
  (8865,23,0),
  (8993,27,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok34 : j34.all run = true := by decide +kernel

end CubesLarge.Scan
