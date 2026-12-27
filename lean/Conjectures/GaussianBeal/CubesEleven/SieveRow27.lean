import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j27 : List Task := [
  (2688,7439897,38473457415570744247933085359793503945017473077817056891994986013)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok27 : j27.all run = true := by decide +kernel

end CubesEleven.Scan
