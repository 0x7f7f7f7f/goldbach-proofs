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
theorem sweep0_0 : sweep 0 [2,4,8,9,13,14,15] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep0_7 : sweep 0 [17,18,19,20,23,25,27] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep0_14 : sweep 0 [32,54,55,62,63,67,86] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep0_21 : sweep 0 [87,96,101,109,110,111,126] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep0_28 : sweep 0 [156,157,192,193,255,292,293] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep0_35 : sweep 0 [312,313,482,43,441,630,4692] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep0_42 : sweep 0 [4693] = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem sweep0 : sweep 0 (rows 0) = true := by
  have h := sweepAppend sweep0_0 (sweepAppend sweep0_7 (sweepAppend sweep0_14 (sweepAppend sweep0_21 (sweepAppend sweep0_28 (sweepAppend sweep0_35 (sweep0_42))))))
  exact completeRows h (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo0_0 : geometry 0 0 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo0_800 : geometry 0 800 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo0_1600 : geometry 0 1600 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo0_2400 : geometry 0 2400 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo0_3200 : geometry 0 3200 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo0_4000 : geometry 0 4000 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo0_4800 : geometry 0 4800 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo0_5600 : geometry 0 5600 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo0_6400 : geometry 0 6400 218 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem geo0 : geometry 0 0 (count 0) = true := by
  have h := geoAppend geo0_0 (geoAppend geo0_800 (geoAppend geo0_1600 (geoAppend geo0_2400 (geoAppend geo0_3200 (geoAppend geo0_4000 (geoAppend geo0_4800 (geoAppend geo0_5600 (geo0_6400))))))))
  exact completeKeys h (by decide +kernel)

end F.PH5Support.FreePair
