import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j80 : List Task := [
  (5380,527471870828004196157243603619414016,0),
  (5381,31901471898837980949691369446728269824,0),
  (5504,6932185,0),
  (5505,129286518341632,0),
  (5506,1726362593360118546432,0),
  (5507,31400148112556159740715991040,0),
  (5508,7582293608940125636377343135055872,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok80 : j80.all run = true := by decide +kernel

end CubesEleven.Scan
