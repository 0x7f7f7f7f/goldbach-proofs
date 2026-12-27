import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j51 : List Task := [
  (3712,6395416,0),
  (3713,107434714595328,0),
  (3714,1870459767037464936448,0),
  (3715,31439740433148538846187618304,0),
  (3716,485938011964988888196242464990822400,0),
  (3717,12682269316795549351729182562892529746837504,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok51 : j51.all run = true := by decide +kernel

end CubesEleven.Scan
