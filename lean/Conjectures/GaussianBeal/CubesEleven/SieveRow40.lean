import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j40 : List Task := [
  (3200,7439899,0),
  (3201,98432446365696,0),
  (3202,1875055127507243106304,0),
  (3203,27744965619317811300637081600,0),
  (3204,506367944407242118816788895112364032,0),
  (3205,8849585276801284988041201419543726719500288,0)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok40 : j40.all run = true := by decide +kernel

end CubesEleven.Scan
