import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j28 : List Task := [
  (2689,98501165842432,205376135244247792090371010649153695907444958483195915271435618552369388517034589614056863444051256492060512878592)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok28 : j28.all run = true := by decide +kernel

end CubesEleven.Scan
