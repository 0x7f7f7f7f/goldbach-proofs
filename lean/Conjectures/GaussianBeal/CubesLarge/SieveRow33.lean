import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j33 : List Task := [
  (2146,1430,0),
  (2273,1495,0),
  (2274,1498,0),
  (2337,1556,0),
  (2338,1686,0),
  (2529,1498,0),
  (2530,23,0),
  (2657,1497,0),
  (2658,22,0),
  (2849,1755,0),
  (3105,1493,0),
  (3233,1755,0),
  (3297,1885,0),
  (3425,1625,0),
  (3489,1625,0),
  (3617,1885,0),
  (4065,1561,0),
  (4193,1885,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok33 : j33.all run = true := by decide +kernel

end CubesLarge.Scan
