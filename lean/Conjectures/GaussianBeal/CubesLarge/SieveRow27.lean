import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j27 : List Task := [
  (739,6645204,6029335),
  (740,458331671,0),
  (741,32604788181,0),
  (742,1674422347093,1443115040790),
  (743,102622210131287,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok27 : j27.all run = true := by decide +kernel

end CubesLarge.Scan
