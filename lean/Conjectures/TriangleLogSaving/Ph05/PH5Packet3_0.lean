import Conjectures.TriangleLogSaving.Ph05.PH5Families3

namespace F.PH5Support.Batch
def part3_0 : List Family := [f3_0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_0_pass : part3_0.all (familyOk 3) = true := by decide +kernel
def part3_1 : List Family := [f3_1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_1_pass : part3_1.all (familyOk 3) = true := by decide +kernel
def part3_2 : List Family := [f3_2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_2_pass : part3_2.all (familyOk 3) = true := by decide +kernel
def part3_3 : List Family := [f3_3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_3_pass : part3_3.all (familyOk 3) = true := by decide +kernel
def part3_4 : List Family := [f3_4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_4_pass : part3_4.all (familyOk 3) = true := by decide +kernel
def part3_5 : List Family := [f3_5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_5_pass : part3_5.all (familyOk 3) = true := by decide +kernel
def part3_6 : List Family := [f3_6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_6_pass : part3_6.all (familyOk 3) = true := by decide +kernel
def part3_7 : List Family := [f3_7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_7_pass : part3_7.all (familyOk 3) = true := by decide +kernel
def part3_8 : List Family := [f3_8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_8_pass : part3_8.all (familyOk 3) = true := by decide +kernel
def part3_9 : List Family := [f3_9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_9_pass : part3_9.all (familyOk 3) = true := by decide +kernel
def part3_10 : List Family := [f3_10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_10_pass : part3_10.all (familyOk 3) = true := by decide +kernel
def part3_11 : List Family := [f3_11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_11_pass : part3_11.all (familyOk 3) = true := by decide +kernel
def part3_12 : List Family := [f3_12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_12_pass : part3_12.all (familyOk 3) = true := by decide +kernel
def part3_13 : List Family := [f3_13]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_13_pass : part3_13.all (familyOk 3) = true := by decide +kernel
def part3_14 : List Family := [f3_14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_14_pass : part3_14.all (familyOk 3) = true := by decide +kernel
def part3_15 : List Family := [f3_15]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_15_pass : part3_15.all (familyOk 3) = true := by decide +kernel
def part3_16 : List Family := [f3_16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_16_pass : part3_16.all (familyOk 3) = true := by decide +kernel
def part3_17 : List Family := [f3_17]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_17_pass : part3_17.all (familyOk 3) = true := by decide +kernel
def part3_18 : List Family := [f3_18]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_18_pass : part3_18.all (familyOk 3) = true := by decide +kernel
def part3_19 : List Family := [f3_19]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_19_pass : part3_19.all (familyOk 3) = true := by decide +kernel
def part3_20 : List Family := [f3_20]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part3_20_pass : part3_20.all (familyOk 3) = true := by decide +kernel
def sheet3_0 : List Family := part3_0 ++ part3_1 ++ part3_2 ++ part3_3 ++ part3_4 ++ part3_5 ++ part3_6 ++ part3_7 ++ part3_8 ++ part3_9 ++ part3_10 ++ part3_11 ++ part3_12 ++ part3_13 ++ part3_14 ++ part3_15 ++ part3_16 ++ part3_17 ++ part3_18 ++ part3_19 ++ part3_20
theorem sheet3_0_pass : sheet3_0.all (familyOk 3) = true := by
  simp only [sheet3_0,List.all_append,Bool.and_self,part3_0_pass,part3_1_pass,part3_2_pass,part3_3_pass,part3_4_pass,part3_5_pass,part3_6_pass,part3_7_pass,part3_8_pass,part3_9_pass,part3_10_pass,part3_11_pass,part3_12_pass,part3_13_pass,part3_14_pass,part3_15_pass,part3_16_pass,part3_17_pass,part3_18_pass,part3_19_pass,part3_20_pass]
end F.PH5Support.Batch
