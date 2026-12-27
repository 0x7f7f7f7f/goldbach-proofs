import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j71 : List Task := [
  (4609,107370273308672,195599225810357787731238607393760975791165199604520034762183750578251072762670684681109081313381657040487920435200)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok71 : j71.all run = true := by decide +kernel

end CubesEleven.Scan
