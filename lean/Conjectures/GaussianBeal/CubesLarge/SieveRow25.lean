import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j25 : List Task := [
  (626,6150248676032431760967319,103892458941342518345752),
  (627,1652539972503927625113,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok25 : j25.all run = true := by decide +kernel

end CubesLarge.Scan
