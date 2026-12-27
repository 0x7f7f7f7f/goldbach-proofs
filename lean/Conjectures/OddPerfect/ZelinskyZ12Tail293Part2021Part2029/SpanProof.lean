import Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029.Segments0

namespace Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.SmallRows
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 16384 in
theorem interval293 : Span 17 293 2021 2029 :=
  (Span.join piece2021
 (Span.join piece2027
 piece2028))

end Conjectures.OddPerfect.ZelinskyZ12Tail293Part2021Part2029
