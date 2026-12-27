import Conjectures.GaussianBeal.FourthSum.SieveDefs

namespace G4S.Scan

def j24 : List Task := [
  (495,552517674072766387869555891380915002945006504646759331918377786120864000),
  (455,446407292532336784167059368886197398129672608),
  (438,13846328059138942983)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem ok24 : j24.all run = true := by decide +kernel

end G4S.Scan
