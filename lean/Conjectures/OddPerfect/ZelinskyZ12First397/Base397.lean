import Conjectures.OddPerfect.ZelinskyZ12First397.Cut397

namespace Conjectures.OddPerfect.ZelinskyZ12First397

namespace Z12Reg397
open Z12Pair Zed08

def high (x : ℕ) : Bool :=
  stepCheck (101235*x) (101376*(x-1)) (cut x) 3 fun y =>
    (65536 < y && !(gcdSmall 9 y)) ||
      stronger (101235*x*y) (101376*(x-1)*(y-1)) y

def highBand (a b : ℕ) : Bool :=
  stepCheck 101235 101376 a 4 (fun x => b < x || high x)

set_option maxHeartbeats 8500000 in
theorem high1399 : highBand 1109 1399 = true := by decide +kernel

end Z12Reg397

end Conjectures.OddPerfect.ZelinskyZ12First397
