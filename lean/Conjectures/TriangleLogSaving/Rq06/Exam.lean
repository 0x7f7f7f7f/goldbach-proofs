import Mathlib.Tactic.IntervalCases
import Conjectures.TriangleLogSaving.Rq06.Trial0
import Conjectures.TriangleLogSaving.Rq06.Trial1
import Conjectures.TriangleLogSaving.Rq06.Trial2
import Conjectures.TriangleLogSaving.Rq06.Trial3
import Conjectures.TriangleLogSaving.Rq06.Trial4
import Conjectures.TriangleLogSaving.Rq06.Trial5
import Conjectures.TriangleLogSaving.Rq06.Trial6
import Conjectures.TriangleLogSaving.Rq06.Trial7

namespace RQSixData
set_option maxRecDepth 8192 in
set_option maxHeartbeats 25000000 in
lemma complete (i : ℕ) (hi : i < 53) : exam i = true := by
  interval_cases i
  · exact exam0
  · exact exam1
  · exact exam2
  · exact exam3
  · exact exam4
  · exact exam5
  · exact exam6
  · exact exam7
  · exact exam8
  · exact exam9
  · exact exam10
  · exact exam11
  · exact exam12
  · exact exam13
  · exact exam14
  · exact exam15
  · exact exam16
  · exact exam17
  · exact exam18
  · exact exam19
  · exact exam20
  · exact exam21
  · exact exam22
  · exact exam23
  · exact exam24
  · exact exam25
  · exact exam26
  · exact exam27
  · exact exam28
  · exact exam29
  · exact exam30
  · exact exam31
  · exact exam32
  · exact exam33
  · exact exam34
  · exact exam35
  · exact exam36
  · exact exam37
  · exact exam38
  · exact exam39
  · exact exam40
  · exact exam41
  · exact exam42
  · exact exam43
  · exact exam44
  · exact exam45
  · exact exam46
  · exact exam47
  · exact exam48
  · exact exam49
  · exact exam50
  · exact exam51
  · exact exam52
end RQSixData
