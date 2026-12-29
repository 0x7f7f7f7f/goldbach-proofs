import Conjectures.TriangleLogSaving.Rt01.LocalTest

namespace RTTrace
set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma pass64 : exam 64 = true := by decide +kernel

end RTTrace
