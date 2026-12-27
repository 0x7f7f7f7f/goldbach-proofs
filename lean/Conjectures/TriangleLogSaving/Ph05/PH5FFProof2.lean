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
theorem sweep2_0 : sweep 2 [2,4,8,9,13,14,15] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep2_7 : sweep 2 [17,18,19,20,23,25,27] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep2_14 : sweep 2 [32,54,55,62,63,67,86] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep2_21 : sweep 2 [87,96,101,109,110,111,126] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep2_28 : sweep 2 [156,157,192,193,255,292,293] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep2_35 : sweep 2 [312,313,482,43,441,4692,4693] = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem sweep2 : sweep 2 (rows 2) = true := by
  have h := sweepAppend sweep2_0 (sweepAppend sweep2_7 (sweepAppend sweep2_14 (sweepAppend sweep2_21 (sweepAppend sweep2_28 (sweep2_35)))))
  exact completeRows h (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo2_0 : geometry 2 0 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo2_800 : geometry 2 800 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo2_1600 : geometry 2 1600 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo2_2400 : geometry 2 2400 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo2_3200 : geometry 2 3200 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo2_4000 : geometry 2 4000 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo2_4800 : geometry 2 4800 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo2_5600 : geometry 2 5600 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo2_6400 : geometry 2 6400 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo2_7200 : geometry 2 7200 728 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem geo2 : geometry 2 0 (count 2) = true := by
  have h := geoAppend geo2_0 (geoAppend geo2_800 (geoAppend geo2_1600 (geoAppend geo2_2400 (geoAppend geo2_3200 (geoAppend geo2_4000 (geoAppend geo2_4800 (geoAppend geo2_5600 (geoAppend geo2_6400 (geo2_7200)))))))))
  exact completeKeys h (by decide +kernel)

end F.PH5Support.FreePair
