import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j9 : List Task := [
  (1536,6133785,36826734809386979209255715360361201667367560132975852421920933462)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok9 : j9.all run = true := by decide +kernel

end CubesEleven.Scan
