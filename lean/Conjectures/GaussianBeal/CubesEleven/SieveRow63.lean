import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j63 : List Task := [
  (4225,107638742319104,196200378190625046873777200347201800257077566584830515936748324171245957464890843672792389785928342041609755426816)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok63 : j63.all run = true := by decide +kernel

end CubesEleven.Scan
