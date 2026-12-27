import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j7 : List Task := [
  (480,15195643755738042712274192016582867767099679855790657740033297511471721469918061576),
  (444,11152351320503056735245707275),
  (509,309607039232),
  (2636,11)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok7 : j7.all run = true := by decide +kernel

end G4S.Scan
