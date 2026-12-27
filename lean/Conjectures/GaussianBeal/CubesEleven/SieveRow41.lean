import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j41 : List Task := [
  (3206,36194109457215201358712470756508290724206215168,0),
  (3328,9275031,0),
  (3329,107434697818112,0),
  (3330,1798996648150349905920,0),
  (3331,26487073581642306774710091776,0),
  (3332,526497681341728801862193387206082560,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok41 : j41.all run = true := by decide +kernel

end CubesEleven.Scan
