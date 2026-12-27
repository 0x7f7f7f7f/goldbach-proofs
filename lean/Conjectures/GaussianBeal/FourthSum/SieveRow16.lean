import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j16 : List Task := [
  (474,14150322313946756403321734579881019073308611859258366590642052159082864650),
  (452,10899682557598465457180677630172646614025),
  (602,11820607498),
  (5016,10)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok16 : j16.all run = true := by decide +kernel

end G4S.Scan
