import Conjectures.TriangleLogSaving.Ph05.PH5Tiny

/- SPDX-License-Identifier: Apache-2.0
   PH05 branch 424. Paired minimal 179-row subsystems.
   Packed integer relation and clique audit adapted from the public
   Conjectures.TriangleLogSaving.Ow05 proof in goldbach-proofs. -/
namespace F.Tiny

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data6 : valid 6 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch6_0 : ((List.range' 0 40).all (sub 6)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch6_40 : ((List.range' 40 78).all (sub 6)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch6_118 : ((List.range' 118 26).all (sub 6)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch6_144 : ((List.range' 144 21).all (sub 6)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch6_165 : ((List.range' 165 14).all (sub 6)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start6 : audit 6 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 6) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch6_0,batch6_40,batch6_118,batch6_144,batch6_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data7 : valid 7 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch7_0 : ((List.range' 0 40).all (sub 7)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch7_40 : ((List.range' 40 78).all (sub 7)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch7_118 : ((List.range' 118 26).all (sub 7)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch7_144 : ((List.range' 144 21).all (sub 7)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch7_165 : ((List.range' 165 14).all (sub 7)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start7 : audit 7 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 7) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch7_0,batch7_40,batch7_118,batch7_144,batch7_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data8 : valid 8 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch8_0 : ((List.range' 0 40).all (sub 8)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch8_40 : ((List.range' 40 78).all (sub 8)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch8_118 : ((List.range' 118 26).all (sub 8)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch8_144 : ((List.range' 144 21).all (sub 8)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch8_165 : ((List.range' 165 14).all (sub 8)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start8 : audit 8 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 8) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch8_0,batch8_40,batch8_118,batch8_144,batch8_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data9 : valid 9 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch9_0 : ((List.range' 0 40).all (sub 9)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch9_40 : ((List.range' 40 78).all (sub 9)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch9_118 : ((List.range' 118 26).all (sub 9)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch9_144 : ((List.range' 144 21).all (sub 9)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch9_165 : ((List.range' 165 14).all (sub 9)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start9 : audit 9 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 9) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch9_0,batch9_40,batch9_118,batch9_144,batch9_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data10 : valid 10 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch10_0 : ((List.range' 0 40).all (sub 10)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch10_40 : ((List.range' 40 78).all (sub 10)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch10_118 : ((List.range' 118 26).all (sub 10)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch10_144 : ((List.range' 144 21).all (sub 10)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch10_165 : ((List.range' 165 14).all (sub 10)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start10 : audit 10 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 10) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch10_0,batch10_40,batch10_118,batch10_144,batch10_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data11 : valid 11 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch11_0 : ((List.range' 0 40).all (sub 11)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch11_40 : ((List.range' 40 78).all (sub 11)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch11_118 : ((List.range' 118 26).all (sub 11)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch11_144 : ((List.range' 144 21).all (sub 11)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch11_165 : ((List.range' 165 14).all (sub 11)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start11 : audit 11 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 11) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch11_0,batch11_40,batch11_118,batch11_144,batch11_165,Bool.and_self]

end F.Tiny
