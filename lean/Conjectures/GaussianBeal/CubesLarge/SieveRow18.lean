import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j18 : List Task := [
  (574,1950010899464347027245,414332608833650711),
  (575,111830602458657,0),
  (609,1494,0),
  (610,99670,0),
  (611,6391380,6029338)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok18 : j18.all run = true := by decide +kernel

end CubesLarge.Scan
