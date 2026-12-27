import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j28 : List Task := [
  (466,16083517727436754615053529058274422448628815645207570946204685),
  (463,392798184550809623365318176310052845962109170816882376992),
  (432,10745816074),
  (3486,11)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28 : j28.all run = true := by decide +kernel

end G4S.Scan
