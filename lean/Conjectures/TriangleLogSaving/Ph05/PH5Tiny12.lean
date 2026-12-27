import Conjectures.TriangleLogSaving.Ph05.PH5Tiny

/- SPDX-License-Identifier: Apache-2.0
   PH05 branch 424. Paired minimal 179-row subsystems.
   Packed integer relation and clique audit adapted from the public
   Conjectures.TriangleLogSaving.Ow05 proof in goldbach-proofs. -/
namespace F.Tiny

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data12 : valid 12 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch12_0 : ((List.range' 0 40).all (sub 12)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch12_40 : ((List.range' 40 78).all (sub 12)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch12_118 : ((List.range' 118 26).all (sub 12)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch12_144 : ((List.range' 144 21).all (sub 12)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch12_165 : ((List.range' 165 14).all (sub 12)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start12 : audit 12 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 12) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch12_0,batch12_40,batch12_118,batch12_144,batch12_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data13 : valid 13 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch13_0 : ((List.range' 0 40).all (sub 13)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch13_40 : ((List.range' 40 78).all (sub 13)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch13_118 : ((List.range' 118 26).all (sub 13)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch13_144 : ((List.range' 144 21).all (sub 13)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch13_165 : ((List.range' 165 14).all (sub 13)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start13 : audit 13 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 13) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch13_0,batch13_40,batch13_118,batch13_144,batch13_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data14 : valid 14 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch14_0 : ((List.range' 0 40).all (sub 14)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch14_40 : ((List.range' 40 78).all (sub 14)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch14_118 : ((List.range' 118 26).all (sub 14)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch14_144 : ((List.range' 144 21).all (sub 14)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch14_165 : ((List.range' 165 14).all (sub 14)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start14 : audit 14 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 14) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch14_0,batch14_40,batch14_118,batch14_144,batch14_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data15 : valid 15 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch15_0 : ((List.range' 0 40).all (sub 15)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch15_40 : ((List.range' 40 78).all (sub 15)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch15_118 : ((List.range' 118 26).all (sub 15)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch15_144 : ((List.range' 144 21).all (sub 15)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch15_165 : ((List.range' 165 14).all (sub 15)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start15 : audit 15 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 15) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch15_0,batch15_40,batch15_118,batch15_144,batch15_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data16 : valid 16 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch16_0 : ((List.range' 0 40).all (sub 16)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch16_40 : ((List.range' 40 78).all (sub 16)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch16_118 : ((List.range' 118 26).all (sub 16)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch16_144 : ((List.range' 144 21).all (sub 16)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch16_165 : ((List.range' 165 14).all (sub 16)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start16 : audit 16 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 16) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch16_0,batch16_40,batch16_118,batch16_144,batch16_165,Bool.and_self]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 100000000 in
theorem data17 : valid 17 := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch17_0 : ((List.range' 0 40).all (sub 17)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch17_40 : ((List.range' 40 78).all (sub 17)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch17_118 : ((List.range' 118 26).all (sub 17)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch17_144 : ((List.range' 144 21).all (sub 17)) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 120000000 in
theorem batch17_165 : ((List.range' 165 14).all (sub 17)) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem start17 : audit 17 3 [] pool = true := by
  rw [audit,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  change pool.all (sub 17) = true
  have h : pool = List.range' 0 40 ++ List.range' 40 78 ++ List.range' 118 26 ++ List.range' 144 21 ++ List.range' 165 14 := by decide +kernel
  rw [h]
  simp only [List.all_append,batch17_0,batch17_40,batch17_118,batch17_144,batch17_165,Bool.and_self]

end F.Tiny
