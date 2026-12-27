import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j14 : List Task := [
  (1920,7706265,33483895662650850672553065229186095415342226523754863577618036123)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14 : j14.all run = true := by decide +kernel

end CubesEleven.Scan
