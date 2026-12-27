import Conjectures.GaussianBeal.QuarticSevenLow.Zero

namespace GQ7L.AtZero

set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_0 : row base1 0 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_1 : row base1 1 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_2 : row base1 2 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_3 : row base1 3 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_4 : row base1 4 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_5 : row base1 5 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_6 : row base1 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_7 : row base1 7 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_8 : row base1 8 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_9 : row base1 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_10 : row base1 10 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_11 : row base1 11 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_12 : row base1 12 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_13 : row base1 13 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_14 : row base1 14 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_15 : row base1 15 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_16 : row base1 16 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_17 : row base1 17 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_18 : row base1 18 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_19 : row base1 19 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_20 : row base1 20 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_21 : row base1 21 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_22 : row base1 22 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_23 : row base1 23 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_24 : row base1 24 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_25 : row base1 25 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_26 : row base1 26 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok1_27 : row base1 27 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem pass1 : pass base1 = true := by
  simp only [pass,show List.range 28 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] by decide,
    List.all_cons,List.all_nil,Bool.and_true,
    ok1_0, ok1_1, ok1_2, ok1_3, ok1_4, ok1_5, ok1_6, ok1_7, ok1_8, ok1_9, ok1_10, ok1_11, ok1_12, ok1_13, ok1_14, ok1_15, ok1_16, ok1_17, ok1_18, ok1_19, ok1_20, ok1_21, ok1_22, ok1_23, ok1_24, ok1_25, ok1_26, ok1_27]

end GQ7L.AtZero
