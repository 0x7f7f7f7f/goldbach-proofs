import Conjectures.TriangleLogSaving.Ph05.PH5Families2

namespace F.PH5Support.Batch
def part2_0 : List Family := [f2_0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_0_pass : part2_0.all (familyOk 2) = true := by decide +kernel
def part2_1 : List Family := [f2_1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_1_pass : part2_1.all (familyOk 2) = true := by decide +kernel
def part2_2 : List Family := [f2_2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_2_pass : part2_2.all (familyOk 2) = true := by decide +kernel
def part2_3 : List Family := [f2_3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_3_pass : part2_3.all (familyOk 2) = true := by decide +kernel
def part2_4 : List Family := [f2_4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_4_pass : part2_4.all (familyOk 2) = true := by decide +kernel
def part2_5 : List Family := [f2_5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_5_pass : part2_5.all (familyOk 2) = true := by decide +kernel
def part2_6 : List Family := [f2_6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_6_pass : part2_6.all (familyOk 2) = true := by decide +kernel
def part2_7 : List Family := [f2_7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_7_pass : part2_7.all (familyOk 2) = true := by decide +kernel
def part2_8 : List Family := [f2_8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_8_pass : part2_8.all (familyOk 2) = true := by decide +kernel
def part2_9 : List Family := [f2_9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_9_pass : part2_9.all (familyOk 2) = true := by decide +kernel
def part2_10 : List Family := [f2_10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_10_pass : part2_10.all (familyOk 2) = true := by decide +kernel
def part2_11 : List Family := [f2_11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_11_pass : part2_11.all (familyOk 2) = true := by decide +kernel
def part2_12 : List Family := [f2_12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_12_pass : part2_12.all (familyOk 2) = true := by decide +kernel
def part2_13 : List Family := [f2_13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_13_pass : part2_13.all (familyOk 2) = true := by decide +kernel
def part2_14 : List Family := [f2_14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_14_pass : part2_14.all (familyOk 2) = true := by decide +kernel
def part2_15 : List Family := [f2_15]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_15_pass : part2_15.all (familyOk 2) = true := by decide +kernel
def part2_16 : List Family := [f2_16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_16_pass : part2_16.all (familyOk 2) = true := by decide +kernel
def part2_17 : List Family := [f2_17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_17_pass : part2_17.all (familyOk 2) = true := by decide +kernel
def part2_18 : List Family := [f2_18]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_18_pass : part2_18.all (familyOk 2) = true := by decide +kernel
def part2_19 : List Family := [f2_19]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_19_pass : part2_19.all (familyOk 2) = true := by decide +kernel
def part2_20 : List Family := [f2_20]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part2_20_pass : part2_20.all (familyOk 2) = true := by decide +kernel
def sheet2_0 : List Family := part2_0 ++ part2_1 ++ part2_2 ++ part2_3 ++ part2_4 ++ part2_5 ++ part2_6 ++ part2_7 ++ part2_8 ++ part2_9 ++ part2_10 ++ part2_11 ++ part2_12 ++ part2_13 ++ part2_14 ++ part2_15 ++ part2_16 ++ part2_17 ++ part2_18 ++ part2_19 ++ part2_20
theorem sheet2_0_pass : sheet2_0.all (familyOk 2) = true := by
  simp only [sheet2_0,List.all_append,Bool.and_self,part2_0_pass,part2_1_pass,part2_2_pass,part2_3_pass,part2_4_pass,part2_5_pass,part2_6_pass,part2_7_pass,part2_8_pass,part2_9_pass,part2_10_pass,part2_11_pass,part2_12_pass,part2_13_pass,part2_14_pass,part2_15_pass,part2_16_pass,part2_17_pass,part2_18_pass,part2_19_pass,part2_20_pass]
end F.PH5Support.Batch
