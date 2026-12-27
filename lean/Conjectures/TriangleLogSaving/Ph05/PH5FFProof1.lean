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
theorem sweep1_0 : sweep 1 [2,4,8,9,13,14,15] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep1_7 : sweep 1 [17,18,19,20,23,25,27] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep1_14 : sweep 1 [32,54,55,62,63,67,86] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep1_21 : sweep 1 [87,96,101,109,110,111,126] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep1_28 : sweep 1 [156,157,192,193,255,292,293] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep1_35 : sweep 1 [312,313,482,43,441,630,4692] = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem sweep1_42 : sweep 1 [4693] = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem sweep1 : sweep 1 (rows 1) = true := by
  have h := sweepAppend sweep1_0 (sweepAppend sweep1_7 (sweepAppend sweep1_14 (sweepAppend sweep1_21 (sweepAppend sweep1_28 (sweepAppend sweep1_35 (sweep1_42))))))
  exact completeRows h (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo1_0 : geometry 1 0 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo1_800 : geometry 1 800 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo1_1600 : geometry 1 1600 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo1_2400 : geometry 1 2400 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo1_3200 : geometry 1 3200 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo1_4000 : geometry 1 4000 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo1_4800 : geometry 1 4800 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo1_5600 : geometry 1 5600 800 = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem geo1_6400 : geometry 1 6400 170 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem geo1 : geometry 1 0 (count 1) = true := by
  have h := geoAppend geo1_0 (geoAppend geo1_800 (geoAppend geo1_1600 (geoAppend geo1_2400 (geoAppend geo1_3200 (geoAppend geo1_4000 (geoAppend geo1_4800 (geoAppend geo1_5600 (geo1_6400))))))))
  exact completeKeys h (by decide +kernel)

end F.PH5Support.FreePair
