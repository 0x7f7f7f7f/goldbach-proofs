import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j34 : List Task := [
  (3072,6907544,40143047017791680292405821436275961352621936931991568723299890644)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok34 : j34.all run = true := by decide +kernel

end CubesEleven.Scan
