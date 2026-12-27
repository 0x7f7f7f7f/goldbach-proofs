import Conjectures.GaussianBeal.CubesSeven.SieveDefs

namespace CubesSeven.Scan

def j14 : List Task := [
  (2560,8214040,0),
  (2561,94445626195968,0),
  (2562,1575294410409556049920,0),
  (2563,27667287413041088506516996096,0),
  (2564,443740300328266559350545021602365440,0),
  (2565,31901471898837980949691369446728269824,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok14 : j14.all run = true := by decide +kernel

end CubesSeven.Scan
