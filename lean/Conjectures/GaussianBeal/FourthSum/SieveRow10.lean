import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j10 : List Task := [
  (477,579413311714492632411134598327519586054664007323815625643800812970640043966720),
  (507,317261236630616313687294968096),
  (1109,393600),
  (1108,8201),
  (1617,288)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10 : j10.all run = true := by decide +kernel

end G4S.Scan
