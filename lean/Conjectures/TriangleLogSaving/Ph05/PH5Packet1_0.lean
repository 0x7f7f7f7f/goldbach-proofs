import Conjectures.TriangleLogSaving.Ph05.PH5Families1

namespace F.PH5Support.Batch
def part1_0 : List Family := [f1_0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_0_pass : part1_0.all (familyOk 1) = true := by decide +kernel
def part1_1 : List Family := [f1_1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_1_pass : part1_1.all (familyOk 1) = true := by decide +kernel
def part1_2 : List Family := [f1_2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_2_pass : part1_2.all (familyOk 1) = true := by decide +kernel
def part1_3 : List Family := [f1_3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_3_pass : part1_3.all (familyOk 1) = true := by decide +kernel
def part1_4 : List Family := [f1_4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_4_pass : part1_4.all (familyOk 1) = true := by decide +kernel
def part1_5 : List Family := [f1_5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_5_pass : part1_5.all (familyOk 1) = true := by decide +kernel
def part1_6 : List Family := [f1_6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_6_pass : part1_6.all (familyOk 1) = true := by decide +kernel
def part1_7 : List Family := [f1_7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_7_pass : part1_7.all (familyOk 1) = true := by decide +kernel
def part1_8 : List Family := [f1_8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_8_pass : part1_8.all (familyOk 1) = true := by decide +kernel
def part1_9 : List Family := [f1_9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_9_pass : part1_9.all (familyOk 1) = true := by decide +kernel
def part1_10 : List Family := [f1_10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_10_pass : part1_10.all (familyOk 1) = true := by decide +kernel
def part1_11 : List Family := [f1_11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_11_pass : part1_11.all (familyOk 1) = true := by decide +kernel
def part1_12 : List Family := [f1_12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_12_pass : part1_12.all (familyOk 1) = true := by decide +kernel
def part1_13 : List Family := [f1_13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_13_pass : part1_13.all (familyOk 1) = true := by decide +kernel
def part1_14 : List Family := [f1_14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_14_pass : part1_14.all (familyOk 1) = true := by decide +kernel
def part1_15 : List Family := [f1_15]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_15_pass : part1_15.all (familyOk 1) = true := by decide +kernel
def part1_16 : List Family := [f1_16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_16_pass : part1_16.all (familyOk 1) = true := by decide +kernel
def part1_17 : List Family := [f1_17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_17_pass : part1_17.all (familyOk 1) = true := by decide +kernel
def part1_18 : List Family := [f1_18]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_18_pass : part1_18.all (familyOk 1) = true := by decide +kernel
def part1_19 : List Family := [f1_19]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_19_pass : part1_19.all (familyOk 1) = true := by decide +kernel
def part1_20 : List Family := [f1_20]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_20_pass : part1_20.all (familyOk 1) = true := by decide +kernel
def part1_21 : List Family := [f1_21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_21_pass : part1_21.all (familyOk 1) = true := by decide +kernel
def part1_22 : List Family := [f1_22]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_22_pass : part1_22.all (familyOk 1) = true := by decide +kernel
def part1_23 : List Family := [f1_23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part1_23_pass : part1_23.all (familyOk 1) = true := by decide +kernel
def sheet1_0 : List Family := part1_0 ++ part1_1 ++ part1_2 ++ part1_3 ++ part1_4 ++ part1_5 ++ part1_6 ++ part1_7 ++ part1_8 ++ part1_9 ++ part1_10 ++ part1_11 ++ part1_12 ++ part1_13 ++ part1_14 ++ part1_15 ++ part1_16 ++ part1_17 ++ part1_18 ++ part1_19 ++ part1_20 ++ part1_21 ++ part1_22 ++ part1_23
theorem sheet1_0_pass : sheet1_0.all (familyOk 1) = true := by
  simp only [sheet1_0,List.all_append,Bool.and_self,part1_0_pass,part1_1_pass,part1_2_pass,part1_3_pass,part1_4_pass,part1_5_pass,part1_6_pass,part1_7_pass,part1_8_pass,part1_9_pass,part1_10_pass,part1_11_pass,part1_12_pass,part1_13_pass,part1_14_pass,part1_15_pass,part1_16_pass,part1_17_pass,part1_18_pass,part1_19_pass,part1_20_pass,part1_21_pass,part1_22_pass,part1_23_pass]
end F.PH5Support.Batch
