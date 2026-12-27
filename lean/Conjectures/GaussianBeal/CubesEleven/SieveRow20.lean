import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j20 : List Task := [
  (2304,6911514,36826327095104889948761729694232632241208607992336779771091977623)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20 : j20.all run = true := by decide +kernel

end CubesEleven.Scan
