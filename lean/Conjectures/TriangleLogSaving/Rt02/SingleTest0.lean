import Conjectures.TriangleLogSaving.Rt02.SingleTrial

namespace RTTwoSingle

set_option maxRecDepth 8192 in
set_option maxHeartbeats 48000000 in
lemma check_2 : exam true 2 = true := by decide +kernel

end RTTwoSingle
