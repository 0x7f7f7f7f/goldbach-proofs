import Conjectures.GaussianBeal.CubesLarge.SieveDefs

namespace CubesLarge.Scan

def j20 : List Task := [
  (616,6603140003886485,0),
  (617,565313240207038038,396318279042596885),
  (618,28037820861477635351,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok20 : j20.all run = true := by decide +kernel

end CubesLarge.Scan
