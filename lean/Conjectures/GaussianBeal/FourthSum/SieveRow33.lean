import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j33 : List Task := [
  (502,11987249288567527982979761997352477905829433622670349),
  (501,431388972364197528800866064174302789446750535002947840),
  (5186,19),
  (1956,10)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok33 : j33.all run = true := by decide +kernel

end G4S.Scan
