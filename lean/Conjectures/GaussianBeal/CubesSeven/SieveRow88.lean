import Conjectures.GaussianBeal.CubesSeven.SieveDefs

namespace CubesSeven.Scan

def j88 : List Task := [
  (7169,102899178799104,0),
  (7170,1796690523666159501312,0),
  (7171,452860778607750367057805312,0),
  (7296,6383126,36827557307454878410625813026120227005290752127250586602420950359)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok88 : j88.all run = true := by decide +kernel

end CubesSeven.Scan
