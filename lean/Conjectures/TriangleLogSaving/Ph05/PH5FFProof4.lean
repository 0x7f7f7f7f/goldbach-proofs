import Conjectures.TriangleLogSaving.Ph05.PH5FFGeo

namespace F.PH5Support.FreePair

private theorem completeRows {p : Fin 5} {xs : List Nat}
    (h : sweep p xs = true) (eq : rows p = xs) : sweep p (rows p) = true :=
  (congrArg (sweep p) eq).trans h

private theorem completeKeys {p : Fin 5} {n : Nat}
    (h : geometry p 0 n = true) (eq : count p = n) : geometry p 0 (count p) = true :=
  (congrArg (geometry p 0) eq).trans h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep4_0 : sweep 4 [2,4,8,9,13,14,15] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep4_7 : sweep 4 [17,18,19,20,23,25,27] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep4_14 : sweep 4 [32,54,55,62,63,67,86] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep4_21 : sweep 4 [87,96,101,109,110,111,126] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep4_28 : sweep 4 [156,157,192,193,255,292,293] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep4_35 : sweep 4 [312,313,482,43,630,4692,4693] = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem sweep4 : sweep 4 (rows 4) = true := by
  have h := sweepAppend sweep4_0 (sweepAppend sweep4_7 (sweepAppend sweep4_14 (sweepAppend sweep4_21 (sweepAppend sweep4_28 (sweep4_35)))))
  exact completeRows h (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo4_0 : geometry 4 0 633 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem geo4 : geometry 4 0 (count 4) = true := by
  have h := geo4_0
  exact completeKeys h (by decide +kernel)

end F.PH5Support.FreePair
