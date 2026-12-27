import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j25 : List Task := [
  (498,16467913645577047774053895694864309022395007909709971617558308874),
  (456,15710887253175551212453320783223843986571535369),
  (440,9455120532582072066058)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok25 : j25.all run = true := by decide +kernel

end G4S.Scan
