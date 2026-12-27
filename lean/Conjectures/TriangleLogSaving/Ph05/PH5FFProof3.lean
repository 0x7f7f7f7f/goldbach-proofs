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
theorem sweep3_0 : sweep 3 [2,4,8,9,13,14,15] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep3_7 : sweep 3 [17,18,19,20,23,25,27] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep3_14 : sweep 3 [32,54,55,62,63,67,86] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep3_21 : sweep 3 [87,96,101,109,110,111,126] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep3_28 : sweep 3 [156,157,192,193,255,292,293] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep3_35 : sweep 3 [312,313,482,441,630,4692,4693] = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem sweep3 : sweep 3 (rows 3) = true := by
  have h := sweepAppend sweep3_0 (sweepAppend sweep3_7 (sweepAppend sweep3_14 (sweepAppend sweep3_21 (sweepAppend sweep3_28 (sweep3_35)))))
  exact completeRows h (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo3_0 : geometry 3 0 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo3_800 : geometry 3 800 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo3_1600 : geometry 3 1600 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo3_2400 : geometry 3 2400 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo3_3200 : geometry 3 3200 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo3_4000 : geometry 3 4000 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo3_4800 : geometry 3 4800 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo3_5600 : geometry 3 5600 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo3_6400 : geometry 3 6400 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo3_7200 : geometry 3 7200 626 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem geo3 : geometry 3 0 (count 3) = true := by
  have h := geoAppend geo3_0 (geoAppend geo3_800 (geoAppend geo3_1600 (geoAppend geo3_2400 (geoAppend geo3_3200 (geoAppend geo3_4000 (geoAppend geo3_4800 (geoAppend geo3_5600 (geoAppend geo3_6400 (geo3_7200)))))))))
  exact completeKeys h (by decide +kernel)

end F.PH5Support.FreePair
