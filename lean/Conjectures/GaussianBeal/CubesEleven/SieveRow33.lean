import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j33 : List Task := [
  (2944,6387222,0),
  (2945,107437935820800,0),
  (2946,1726363437785048678400,0),
  (2947,33916224974629106710573219840,0),
  (2948,527810888135402733257806378182901760,0),
  (2949,10238108804250170173119374408976117186691072,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok33 : j33.all run = true := by decide +kernel

end CubesEleven.Scan
