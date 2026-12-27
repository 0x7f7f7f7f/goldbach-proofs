import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j35 : List Task := [
  (9057,25,0),
  (9377,20,0),
  (9825,22,0),
  (9953,22,0),
  (10017,24,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35 : j35.all run = true := by decide +kernel

end CubesLarge.Scan
