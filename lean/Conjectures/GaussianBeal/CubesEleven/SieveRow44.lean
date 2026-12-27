import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j44 : List Task := [
  (3457,111693141114880,224460501195414128056569799130832562520511047883752448813616504315839618305865475576580659915186348342174048845824)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok44 : j44.all run = true := by decide +kernel

end CubesEleven.Scan
