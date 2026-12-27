import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j32 : List Task := [
  (2816,6661846,0),
  (2817,115953799004160,0),
  (2818,1727533247788258164736,0),
  (2819,30162812536180586780404219904,0),
  (2820,464834323228714353648800537115623424,0),
  (2821,132655624751338819199927040808918108340224,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok32 : j32.all run = true := by decide +kernel

end CubesEleven.Scan
