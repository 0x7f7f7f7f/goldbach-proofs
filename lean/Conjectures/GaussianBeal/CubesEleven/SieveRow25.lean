import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j25 : List Task := [
  (2435,30202711810594352412814737408,0),
  (2436,507376518916048703834354709600141312,0),
  (2560,6919643,0),
  (2561,116163178659840,0),
  (2562,2092956447453007052800,0),
  (2563,31400440899278097658719240192,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok25 : j25.all run = true := by decide +kernel

end CubesEleven.Scan
