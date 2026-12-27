import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j82 : List Task := [
  (5762,1796690523666159501312,0),
  (5763,103892062623132194701312,0),
  (5888,5867101,0),
  (5889,107156665794560,0),
  (5890,6755399441055744,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok82 : j82.all run = true := by decide +kernel

end CubesEleven.Scan
