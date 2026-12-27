import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j34 : List Task := [
  (469,527076130959055783014611856793355443716714989634396638957539721472),
  (464,15708092774779319928930867160102893555154686528880403031049),
  (431,302317856),
  (938,9225),
  (597,256)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok34 : j34.all run = true := by decide +kernel

end G4S.Scan
