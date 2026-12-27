import Conjectures.GaussianBeal.QuarticSevenLow.Zero

namespace GQ7L.AtZero

set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_0 : row base8 0 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_1 : row base8 1 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_2 : row base8 2 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_3 : row base8 3 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_4 : row base8 4 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_5 : row base8 5 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_6 : row base8 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_7 : row base8 7 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_8 : row base8 8 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_9 : row base8 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_10 : row base8 10 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_11 : row base8 11 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_12 : row base8 12 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_13 : row base8 13 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_14 : row base8 14 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_15 : row base8 15 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_16 : row base8 16 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_17 : row base8 17 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_18 : row base8 18 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_19 : row base8 19 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_20 : row base8 20 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_21 : row base8 21 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_22 : row base8 22 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_23 : row base8 23 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_24 : row base8 24 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_25 : row base8 25 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_26 : row base8 26 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok8_27 : row base8 27 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem pass8 : pass base8 = true := by
  simp only [pass,show List.range 28 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] by decide,
    List.all_cons,List.all_nil,Bool.and_true,
    ok8_0, ok8_1, ok8_2, ok8_3, ok8_4, ok8_5, ok8_6, ok8_7, ok8_8, ok8_9, ok8_10, ok8_11, ok8_12, ok8_13, ok8_14, ok8_15, ok8_16, ok8_17, ok8_18, ok8_19, ok8_20, ok8_21, ok8_22, ok8_23, ok8_24, ok8_25, ok8_26, ok8_27]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_0 : row base17 0 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_1 : row base17 1 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_2 : row base17 2 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_3 : row base17 3 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_4 : row base17 4 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_5 : row base17 5 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_6 : row base17 6 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_7 : row base17 7 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_8 : row base17 8 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_9 : row base17 9 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_10 : row base17 10 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_11 : row base17 11 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_12 : row base17 12 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_13 : row base17 13 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_14 : row base17 14 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_15 : row base17 15 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_16 : row base17 16 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_17 : row base17 17 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_18 : row base17 18 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_19 : row base17 19 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_20 : row base17 20 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_21 : row base17 21 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_22 : row base17 22 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_23 : row base17 23 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_24 : row base17 24 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_25 : row base17 25 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_26 : row base17 26 = true := by decide +kernel
set_option maxRecDepth 64000 in
set_option maxHeartbeats 120000000 in
private theorem ok17_27 : row base17 27 = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem pass17 : pass base17 = true := by
  simp only [pass,show List.range 28 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] by decide,
    List.all_cons,List.all_nil,Bool.and_true,
    ok17_0, ok17_1, ok17_2, ok17_3, ok17_4, ok17_5, ok17_6, ok17_7, ok17_8, ok17_9, ok17_10, ok17_11, ok17_12, ok17_13, ok17_14, ok17_15, ok17_16, ok17_17, ok17_18, ok17_19, ok17_20, ok17_21, ok17_22, ok17_23, ok17_24, ok17_25, ok17_26, ok17_27]

end GQ7L.AtZero
