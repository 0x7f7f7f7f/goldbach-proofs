import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j35 : List Task := [
  (500,14141882334934530296323501422889762884414156602871697646600),
  (499,502609928888908193458944519298136116436574370056559256731936),
  (606,11267805910411277)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok35 : j35.all run = true := by decide +kernel

end G4S.Scan
