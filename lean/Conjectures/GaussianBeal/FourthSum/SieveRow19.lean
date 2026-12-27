import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j19 : List Task := [
  (490,14835879117545894398391907259602143044833109384555232569606316948389615178358792),
  (451,638403608344845346521415432907914477888),
  (599,393536),
  (596,14),
  (3656,8)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok19 : j19.all run = true := by decide +kernel

end G4S.Scan
