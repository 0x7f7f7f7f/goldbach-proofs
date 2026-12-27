import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j10 : List Task := [
  (1537,103174107037696,205068440598477775182251525839664605443156058398624055378622229499187651428780561805531723657511647115216425058304)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok10 : j10.all run = true := by decide +kernel

end CubesEleven.Scan
