import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j77 : List Task := [
  (4998,33406516307398873466020505972427245535958663168,0),
  (5120,6661789,0),
  (5121,116231864582144,0),
  (5122,2021511061489424793600,0),
  (5123,28943917800920619784651931648,0),
  (5124,485933099818913003807311665265901568,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok77 : j77.all run = true := by decide +kernel

end CubesEleven.Scan
