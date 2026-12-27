import Conjectures.GaussianBeal.CubesSeven.SieveDefs

namespace CubesSeven.Scan

def j2 : List Task := [
  (769,1886916706304,224923129654726633825388947102723175696817502626769388306239275477548499072866307775075008030105040242767694921728),
  (896,5858775,0),
  (897,102695218184192,0),
  (1024,5854742,0),
  (1025,107364887822336,0),
  (1026,6473924464345088,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok2 : j2.all run = true := by decide +kernel

end CubesSeven.Scan
