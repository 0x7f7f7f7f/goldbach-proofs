import Conjectures.TriangleLogSaving.Ph05.PH5Tiny

/- SPDX-License-Identifier: Apache-2.0
   PH05 branch 424. Paired minimal 179-row subsystems.
   Packed integer relation and clique audit adapted from the public
   Conjectures.TriangleLogSaving.Ow05 proof in goldbach-proofs. -/
namespace F.Tiny

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data1 : valid 1 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch1_0 : ((List.range' 0 40).all (sub 1)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch1_40 : ((List.range' 40 78).all (sub 1)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch1_118 : ((List.range' 118 26).all (sub 1)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch1_144 : ((List.range' 144 21).all (sub 1)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch1_165 : ((List.range' 165 14).all (sub 1)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start1 : audit 1 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 1) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch1_0,batch1_40,batch1_118,batch1_144,batch1_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data2 : valid 2 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch2_0 : ((List.range' 0 40).all (sub 2)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch2_40 : ((List.range' 40 78).all (sub 2)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch2_118 : ((List.range' 118 26).all (sub 2)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch2_144 : ((List.range' 144 21).all (sub 2)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch2_165 : ((List.range' 165 14).all (sub 2)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start2 : audit 2 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 2) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch2_0,batch2_40,batch2_118,batch2_144,batch2_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data3 : valid 3 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch3_0 : ((List.range' 0 40).all (sub 3)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch3_40 : ((List.range' 40 78).all (sub 3)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch3_118 : ((List.range' 118 26).all (sub 3)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch3_144 : ((List.range' 144 21).all (sub 3)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch3_165 : ((List.range' 165 14).all (sub 3)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start3 : audit 3 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 3) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch3_0,batch3_40,batch3_118,batch3_144,batch3_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data4 : valid 4 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch4_0 : ((List.range' 0 40).all (sub 4)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch4_40 : ((List.range' 40 78).all (sub 4)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch4_118 : ((List.range' 118 26).all (sub 4)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch4_144 : ((List.range' 144 21).all (sub 4)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch4_165 : ((List.range' 165 14).all (sub 4)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start4 : audit 4 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 4) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch4_0,batch4_40,batch4_118,batch4_144,batch4_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data5 : valid 5 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch5_0 : ((List.range' 0 40).all (sub 5)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch5_40 : ((List.range' 40 78).all (sub 5)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch5_118 : ((List.range' 118 26).all (sub 5)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch5_144 : ((List.range' 144 21).all (sub 5)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch5_165 : ((List.range' 165 14).all (sub 5)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start5 : audit 5 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 5) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch5_0,batch5_40,batch5_118,batch5_144,batch5_165,Bool.and_self]

end F.Tiny
