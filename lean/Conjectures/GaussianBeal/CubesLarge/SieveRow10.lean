import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j10 : List Task := [
  (565,2838366285586788798795670071579565450971,2467054299614695005610432747180244598813)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10 : j10.all run = true := by decide +kernel

end CubesLarge.Scan
