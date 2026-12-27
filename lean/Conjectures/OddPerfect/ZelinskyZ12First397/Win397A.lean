import Conjectures.OddPerfect.ZelinskyZ12First397.Cut397

namespace Conjectures.OddPerfect.ZelinskyZ12First397

namespace Z12Reg397
open Z12Pair Zed08

/-- Exact checks on a < y ≤ b for x = 727, the largest search interval. -/
def endBand (a b : ℕ) : Bool :=
  allBetween (fun k =>
    let y := 2*k+1
    !(gcdSmall 9 y) || 3 % Nat.gcd (101235*727) (y-1) != 0 ||
      stronger (101235*727*y) (101376*(727-1)*(y-1)) y)
    20 ((a+1)/2) ((b+1)/2)

set_option maxHeartbeats 8500000 in
theorem endBandAt73907 : endBand 71429 73907 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
theorem endBandAt77933 : endBand 73907 77933 = true := by decide +kernel

set_option maxHeartbeats 8500000 in
theorem endBandAt85147 : endBand 77933 85147 = true := by decide +kernel

end Z12Reg397

end Conjectures.OddPerfect.ZelinskyZ12First397
