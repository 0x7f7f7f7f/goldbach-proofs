import Mathlib.Tactic.IntervalCases
import Conjectures.TriangleLogSaving.Rt02.SingleTest0
import Conjectures.TriangleLogSaving.Rt02.SingleTest1
import Conjectures.TriangleLogSaving.Rt02.SingleTest2
import Conjectures.TriangleLogSaving.Rt02.SingleTest3
import Conjectures.TriangleLogSaving.Rt02.SingleTest4

namespace RTTwoSingle

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem all_checked (r : ℕ) (hr : r < 50) : exam true r = true := by
  interval_cases r
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19
  · exact check_20
  · exact check_21
  · exact check_22
  · exact check_23
  · exact check_24
  · exact check_25
  · exact check_26
  · exact check_27
  · exact check_28
  · exact check_29
  · exact check_30
  · exact check_31
  · exact check_32
  · exact check_33
  · exact check_34
  · exact check_35
  · exact check_36
  · exact check_37
  · exact check_38
  · exact check_39
  · exact check_40
  · exact check_41
  · exact check_42
  · exact check_43
  · exact check_44
  · exact check_45
  · exact check_46
  · exact check_47
  · exact check_48
  · exact check_49

end RTTwoSingle
