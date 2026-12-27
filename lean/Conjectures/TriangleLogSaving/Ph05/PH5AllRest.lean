import Conjectures.TriangleLogSaving.Ph05.PH5RestCheck

/- PH5Rest0 -/
section
namespace F.PH5Support.Rest
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows0_0 : ([0,1,2,3,4,5,6,7,8,9,10,11].all (pass 0)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows0_1 : ([12,13,14,15,16,17,18,19,20,21,22,23].all (pass 0)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows0_2 : ([24,25,26,27,28,29,30,31,32,33,34,35].all (pass 0)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows0_3 : ([36,37,38,39,40,41].all (pass 0)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch0 : batch 0 = true := by
  have parts : List.range (amount 0) = [0,1,2,3,4,5,6,7,8,9,10,11] ++ ([12,13,14,15,16,17,18,19,20,21,22,23] ++ ([24,25,26,27,28,29,30,31,32,33,34,35] ++ ([36,37,38,39,40,41]))) := by decide +kernel
  simp only [batch,parts,List.all_append,Bool.and_eq_true]
  exact ⟨rows0_0,rows0_1,rows0_2,rows0_3⟩
end F.PH5Support.Rest
end

/- PH5Rest1 -/
section
namespace F.PH5Support.Rest
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows1_0 : ([0,1,2,3,4,5,6,7,8,9,10,11].all (pass 1)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows1_1 : ([12,13,14,15,16,17,18,19,20,21,22,23].all (pass 1)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows1_2 : ([24,25,26,27,28,29,30,31,32,33,34,35].all (pass 1)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows1_3 : ([36,37,38,39,40,41,42,43,44,45,46].all (pass 1)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch1 : batch 1 = true := by
  have parts : List.range (amount 1) = [0,1,2,3,4,5,6,7,8,9,10,11] ++ ([12,13,14,15,16,17,18,19,20,21,22,23] ++ ([24,25,26,27,28,29,30,31,32,33,34,35] ++ ([36,37,38,39,40,41,42,43,44,45,46]))) := by decide +kernel
  simp only [batch,parts,List.all_append,Bool.and_eq_true]
  exact ⟨rows1_0,rows1_1,rows1_2,rows1_3⟩
end F.PH5Support.Rest
end

/- PH5Rest2 -/
section
namespace F.PH5Support.Rest
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows2_0 : ([0,1,2,3,4,5,6,7,8,9,10,11].all (pass 2)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows2_1 : ([12,13,14,15,16,17,18,19,20,21,22,23].all (pass 2)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows2_2 : ([24,25,26,27,28,29,30,31,32,33,34,35].all (pass 2)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows2_3 : ([36,37,38,39,40,41,42,43,44,45,46,47].all (pass 2)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows2_4 : ([48,49,50,51].all (pass 2)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch2 : batch 2 = true := by
  have parts : List.range (amount 2) = [0,1,2,3,4,5,6,7,8,9,10,11] ++ ([12,13,14,15,16,17,18,19,20,21,22,23] ++ ([24,25,26,27,28,29,30,31,32,33,34,35] ++ ([36,37,38,39,40,41,42,43,44,45,46,47] ++ ([48,49,50,51])))) := by decide +kernel
  simp only [batch,parts,List.all_append,Bool.and_eq_true]
  exact ⟨rows2_0,rows2_1,rows2_2,rows2_3,rows2_4⟩
end F.PH5Support.Rest
end

/- PH5Rest3 -/
section
namespace F.PH5Support.Rest
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows3_0 : ([0,1,2,3,4,5,6,7,8,9,10,11].all (pass 3)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows3_1 : ([12,13,14,15,16,17,18,19,20,21,22,23].all (pass 3)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows3_2 : ([24,25,26,27,28,29,30,31,32,33,34,35].all (pass 3)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows3_3 : ([36,37,38,39,40,41,42,43,44,45,46,47].all (pass 3)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem rows3_4 : ([48,49,50].all (pass 3)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch3 : batch 3 = true := by
  have parts : List.range (amount 3) = [0,1,2,3,4,5,6,7,8,9,10,11] ++ ([12,13,14,15,16,17,18,19,20,21,22,23] ++ ([24,25,26,27,28,29,30,31,32,33,34,35] ++ ([36,37,38,39,40,41,42,43,44,45,46,47] ++ ([48,49,50])))) := by decide +kernel
  simp only [batch,parts,List.all_append,Bool.and_eq_true]
  exact ⟨rows3_0,rows3_1,rows3_2,rows3_3,rows3_4⟩
end F.PH5Support.Rest
end

/- PH5Rest4 -/
section
namespace F.PH5Support.Rest
set_option maxRecDepth 16384 in
set_option maxHeartbeats 400000000 in
theorem batch4 : batch 4 = true := by decide +kernel
end F.PH5Support.Rest
end
