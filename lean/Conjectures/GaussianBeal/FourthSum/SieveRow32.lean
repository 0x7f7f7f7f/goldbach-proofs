import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j32 : List Task := [
  (461,383498441263437568128084888563549445828337824562413984),
  (467,411778266591707136900222744484151785032234168668816986467533056),
  (430,10496008),
  (598,8202),
  (1618,9)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32 : j32.all run = true := by decide +kernel

end G4S.Scan
