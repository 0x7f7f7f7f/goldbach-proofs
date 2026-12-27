import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Small353Band0
import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Small353Band1
import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Small353Band2
import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Small353Band3
import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Small353Band4
import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Small353Band5
import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.Small353Band6

namespace Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
open Conjectures.OddPerfect.ZelinskyZ12First313

namespace SmallRows
open WideRows
set_option maxRecDepth 16384 in
set_option maxHeartbeats 180000000 in
theorem span353 : Span 17 353 930 2787 :=
  (Span.join (Span.join band353n0
  (Span.join band353n1
  band353n2))
  (Span.join (Span.join band353n3
  band353n4)
  (Span.join band353n5
  band353n6)))
end SmallRows

end Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
