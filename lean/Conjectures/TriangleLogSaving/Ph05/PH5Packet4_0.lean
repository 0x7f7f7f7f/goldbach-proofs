import Conjectures.TriangleLogSaving.Ph05.PH5Families4

namespace F.PH5Support.Batch
def part4_0 : List Family := [f4_0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_0_pass : part4_0.all (familyOk 4) = true := by decide +kernel
def part4_1 : List Family := [f4_1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_1_pass : part4_1.all (familyOk 4) = true := by decide +kernel
def part4_2 : List Family := [f4_2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_2_pass : part4_2.all (familyOk 4) = true := by decide +kernel
def part4_3 : List Family := [f4_3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_3_pass : part4_3.all (familyOk 4) = true := by decide +kernel
def part4_4 : List Family := [f4_4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_4_pass : part4_4.all (familyOk 4) = true := by decide +kernel
def part4_5 : List Family := [f4_5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_5_pass : part4_5.all (familyOk 4) = true := by decide +kernel
def part4_6 : List Family := [f4_6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_6_pass : part4_6.all (familyOk 4) = true := by decide +kernel
def part4_7 : List Family := [f4_7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_7_pass : part4_7.all (familyOk 4) = true := by decide +kernel
def part4_8 : List Family := [f4_8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_8_pass : part4_8.all (familyOk 4) = true := by decide +kernel
def part4_9 : List Family := [f4_9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_9_pass : part4_9.all (familyOk 4) = true := by decide +kernel
def part4_10 : List Family := [f4_10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_10_pass : part4_10.all (familyOk 4) = true := by decide +kernel
def part4_11 : List Family := [f4_11]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_11_pass : part4_11.all (familyOk 4) = true := by decide +kernel
def part4_12 : List Family := [f4_12]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 350000000 in
theorem part4_12_pass : part4_12.all (familyOk 4) = true := by decide +kernel
def sheet4_0 : List Family := part4_0 ++ part4_1 ++ part4_2 ++ part4_3 ++ part4_4 ++ part4_5 ++ part4_6 ++ part4_7 ++ part4_8 ++ part4_9 ++ part4_10 ++ part4_11 ++ part4_12
theorem sheet4_0_pass : sheet4_0.all (familyOk 4) = true := by
  simp only [sheet4_0,List.all_append,Bool.and_self,part4_0_pass,part4_1_pass,part4_2_pass,part4_3_pass,part4_4_pass,part4_5_pass,part4_6_pass,part4_7_pass,part4_8_pass,part4_9_pass,part4_10_pass,part4_11_pass,part4_12_pass]
end F.PH5Support.Batch
