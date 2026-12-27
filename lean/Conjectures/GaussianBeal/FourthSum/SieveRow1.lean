import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j1 : List Task := [
  (484,17919194954673276471816326530328978490954259315384652213070671839025468072122138824287242),
  (610,12998043812639285453834),
  (4506,15),
  (1446,11)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok1 : j1.all run = true := by decide +kernel

end G4S.Scan
