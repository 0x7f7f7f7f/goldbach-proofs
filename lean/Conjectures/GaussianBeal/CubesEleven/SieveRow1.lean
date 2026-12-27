import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j1 : List Task := [
  (384,6649433,38475453340901467985442507078055455393207885247153762928515184020)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1 : j1.all run = true := by decide +kernel

end CubesEleven.Scan
