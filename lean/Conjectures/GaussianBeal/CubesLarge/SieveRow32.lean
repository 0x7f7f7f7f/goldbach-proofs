import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j32 : List Task := [
  (1377,1688,0),
  (1378,103769,0),
  (1379,95766,25),
  (1505,1366,0),
  (1506,91606,0),
  (1507,1493,24),
  (1697,1885,0),
  (1698,99863,0),
  (1699,26,24),
  (1889,2135,0),
  (1890,1560,0),
  (1953,1755,0),
  (1954,1755,0),
  (2145,1625,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32 : j32.all run = true := by decide +kernel

end CubesLarge.Scan
