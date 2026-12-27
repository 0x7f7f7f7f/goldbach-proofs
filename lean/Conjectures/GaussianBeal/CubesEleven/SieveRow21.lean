import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j21 : List Task := [
  (2305,120287404228608,214695114889721332630333719186259707834675793695782438648942070099724149169721171393438764193518504396641877884928)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok21 : j21.all run = true := by decide +kernel

end CubesEleven.Scan
