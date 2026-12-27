import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j6 : List Task := [
  (488,15560346614763749225400123838754486590539057887679912014463674331022678244269374841866),
  (445,356797833261604069197914407200),
  (616,11268904347250697)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok6 : j6.all run = true := by decide +kernel

end G4S.Scan
