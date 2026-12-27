import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j26 : List Task := [
  (475,396271046160949014020260019086796170508377264970354878137849709312983925024),
  (457,411449315525981965338232380526863469563403895040),
  (613,340342752771302018580736)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok26 : j26.all run = true := by decide +kernel

end G4S.Scan
