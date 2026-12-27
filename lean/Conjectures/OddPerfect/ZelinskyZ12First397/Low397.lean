import Conjectures.OddPerfect.ZelinskyZ12First397.Cut397
import Conjectures.OddPerfect.ZelinskyZ12First397.Data397
import Conjectures.OddPerfect.ZelinskyZ12First397.Divisor

namespace Conjectures.OddPerfect.ZelinskyZ12First397

/-! Checks for the lower end of the sixth-prime interval.
Numerical hints in Data397 are untrusted and checked by Z12Divisor.skip. -/
namespace Z12Reg397

open Z12Pair Zed08

def low (x : ℕ) : Bool :=
  let P := 101235*x
  let T := 101376*(x-1)
  let lo := max (x+1) (T/(T-P)+1)
  allBetween (fun k =>
    let y := 2*k+1
    !(gcdSmall 9 y) || 3 % Nat.gcd P (y-1) != 0 ||
      Z12Divisor.skip (33745*x*y) (33792*(x-1)*(y-1)) 1 y (witness x y))
    20 (lo/2) ((cut x+1)/2)

def lowBand (a b : ℕ) : Bool :=
  stepCheck 101235 101376 a 4 (fun x => b < x || low x)

set_option maxHeartbeats 8500000 in
theorem low1399 : lowBand 1109 1399 = true := by decide +kernel

end Z12Reg397

end Conjectures.OddPerfect.ZelinskyZ12First397
