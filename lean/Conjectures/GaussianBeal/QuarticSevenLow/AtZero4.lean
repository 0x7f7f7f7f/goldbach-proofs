import Conjectures.GaussianBeal.QuarticSevenLow.Zero

namespace GQ7L.AtZero

set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_0 : row base2 0 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_1 : row base2 1 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_2 : row base2 2 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_3 : row base2 3 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_4 : row base2 4 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_5 : row base2 5 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_6 : row base2 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_7 : row base2 7 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_8 : row base2 8 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_9 : row base2 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_10 : row base2 10 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_11 : row base2 11 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_12 : row base2 12 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_13 : row base2 13 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_14 : row base2 14 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_15 : row base2 15 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_16 : row base2 16 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_17 : row base2 17 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_18 : row base2 18 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_19 : row base2 19 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_20 : row base2 20 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_21 : row base2 21 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_22 : row base2 22 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_23 : row base2 23 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_24 : row base2 24 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_25 : row base2 25 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_26 : row base2 26 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok2_27 : row base2 27 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem pass2 : pass base2 = true := by
  simp only [pass,show List.range 28 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] by decide,
    List.all_cons,List.all_nil,Bool.and_true,
    ok2_0, ok2_1, ok2_2, ok2_3, ok2_4, ok2_5, ok2_6, ok2_7, ok2_8, ok2_9, ok2_10, ok2_11, ok2_12, ok2_13, ok2_14, ok2_15, ok2_16, ok2_17, ok2_18, ok2_19, ok2_20, ok2_21, ok2_22, ok2_23, ok2_24, ok2_25, ok2_26, ok2_27]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_0 : row base3 0 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_1 : row base3 1 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_2 : row base3 2 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_3 : row base3 3 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_4 : row base3 4 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_5 : row base3 5 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_6 : row base3 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_7 : row base3 7 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_8 : row base3 8 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_9 : row base3 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_10 : row base3 10 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_11 : row base3 11 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_12 : row base3 12 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_13 : row base3 13 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_14 : row base3 14 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_15 : row base3 15 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_16 : row base3 16 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_17 : row base3 17 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_18 : row base3 18 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_19 : row base3 19 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_20 : row base3 20 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_21 : row base3 21 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_22 : row base3 22 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_23 : row base3 23 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_24 : row base3 24 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_25 : row base3 25 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_26 : row base3 26 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok3_27 : row base3 27 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem pass3 : pass base3 = true := by
  simp only [pass,show List.range 28 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] by decide,
    List.all_cons,List.all_nil,Bool.and_true,
    ok3_0, ok3_1, ok3_2, ok3_3, ok3_4, ok3_5, ok3_6, ok3_7, ok3_8, ok3_9, ok3_10, ok3_11, ok3_12, ok3_13, ok3_14, ok3_15, ok3_16, ok3_17, ok3_18, ok3_19, ok3_20, ok3_21, ok3_22, ok3_23, ok3_24, ok3_25, ok3_26, ok3_27]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_0 : row base7 0 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_1 : row base7 1 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_2 : row base7 2 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_3 : row base7 3 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_4 : row base7 4 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_5 : row base7 5 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_6 : row base7 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_7 : row base7 7 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_8 : row base7 8 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_9 : row base7 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_10 : row base7 10 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_11 : row base7 11 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_12 : row base7 12 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_13 : row base7 13 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_14 : row base7 14 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_15 : row base7 15 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_16 : row base7 16 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_17 : row base7 17 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_18 : row base7 18 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_19 : row base7 19 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_20 : row base7 20 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_21 : row base7 21 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_22 : row base7 22 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_23 : row base7 23 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_24 : row base7 24 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_25 : row base7 25 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_26 : row base7 26 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok7_27 : row base7 27 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem pass7 : pass base7 = true := by
  simp only [pass,show List.range 28 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] by decide,
    List.all_cons,List.all_nil,Bool.and_true,
    ok7_0, ok7_1, ok7_2, ok7_3, ok7_4, ok7_5, ok7_6, ok7_7, ok7_8, ok7_9, ok7_10, ok7_11, ok7_12, ok7_13, ok7_14, ok7_15, ok7_16, ok7_17, ok7_18, ok7_19, ok7_20, ok7_21, ok7_22, ok7_23, ok7_24, ok7_25, ok7_26, ok7_27]

end GQ7L.AtZero
