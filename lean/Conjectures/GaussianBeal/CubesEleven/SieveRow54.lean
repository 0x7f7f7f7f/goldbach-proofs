import Conjectures.GaussianBeal.CubesEleven.SieveDefs

namespace CubesEleven.Scan

def j54 : List Task := [
  (3841,102692013735936,205225829092044850141154012063660766917101698325940323474809228553393080890540324245352031136740258783758766833664)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok54 : j54.all run = true := by decide +kernel

end CubesEleven.Scan
