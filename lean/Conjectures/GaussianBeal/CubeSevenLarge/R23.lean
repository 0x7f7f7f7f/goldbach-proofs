import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList23 : List (Nat × Nat) := [(17, 4), (17, 5), (17, 6), (17, 7), (17, 8), (17, 9), (17, 10), (17, 11), (17, 12), (17, 13), (17, 14), (17, 15), (17, 16), (19, 1), (19, 2), (19, 3), (19, 4), (19, 5)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK23 : ∀ t ∈ rowList23, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 4 at hy
    change 2 ≤ 4*4+y*y at hL
    change 4*4+y*y ≤ 266 at hU
    change Good 17 4 y
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR 17 gs 4 0 [23, 15, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h4 : y < 5
    · obtain rfl : y = 4 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1287, -8, -8), (1415, 1351, 8, -8)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 5 at hy
    change 2 ≤ 5*5+y*y at hL
    change 5*5+y*y ≤ 266 at hU
    change Good 17 5 y
    by_cases h0 : y < 6
    · exact chkR_good' (L := 6) gsOK
        (show chkR 17 gs 5 0 [16, 15, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 6 at hy
    change 2 ≤ 6*6+y*y at hL
    change 6*6+y*y ≤ 266 at hU
    change Good 17 6 y
    by_cases h0 : y < 7
    · exact chkR_good' (L := 7) gsOK
        (show chkR 17 gs 6 0 [17, 17, 17, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 7 at hy
    change 2 ≤ 7*7+y*y at hL
    change 7*7+y*y ≤ 266 at hU
    change Good 17 7 y
    by_cases h0 : y < 8
    · exact chkR_good' (L := 8) gsOK
        (show chkR 17 gs 7 0 [17, 17, 17, 18, 16, 17, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 8 at hy
    change 2 ≤ 8*8+y*y at hL
    change 8*8+y*y ≤ 266 at hU
    change Good 17 8 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 8
    · exact chkR_good' (L := 7) gsOK
        (show chkR 17 gs 8 1 [15, 19, 16, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 9
    · obtain rfl : y = 8 := by omega
      exact good_of_flags (n := 28) gsOK [(1095, 1095, -32, 0), (1607, 1095, 0, -32), (1607, 1607, 32, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 9 at hy
    change 2 ≤ 9*9+y*y at hL
    change 9*9+y*y ≤ 266 at hU
    change Good 17 9 y
    by_cases h0 : y < 10
    · exact chkR_good' (L := 10) gsOK
        (show chkR 17 gs 9 0 [14, 16, 15, 16, 15, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 10 at hy
    change 2 ≤ 10*10+y*y at hL
    change 10*10+y*y ≤ 266 at hU
    change Good 17 10 y
    by_cases h0 : y < 11
    · exact chkR_good' (L := 11) gsOK
        (show chkR 17 gs 10 0 [17, 15, 16, 14, 18, 14, 16, 15, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 11 at hy
    change 2 ≤ 11*11+y*y at hL
    change 11*11+y*y ≤ 266 at hU
    change Good 17 11 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 17 gs 11 0 [17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h3 : y < 12
    · exact chkR_good' (L := 9) gsOK
        (show chkR 17 gs 11 3 [15, 16, 16, 16, 15, 15, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 12 at hy
    change 2 ≤ 12*12+y*y at hL
    change 12*12+y*y ≤ 266 at hU
    change Good 17 12 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 17 gs 12 0 [16, 15, 15, 15, 15, 17, 16, 17, 17, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 12 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 13 at hy
    change 2 ≤ 13*13+y*y at hL
    change 13*13+y*y ≤ 266 at hU
    change Good 17 13 y
    by_cases h0 : y < 10
    · exact chkR_good' (L := 10) gsOK
        (show chkR 17 gs 13 0 [16, 16, 15, 19, 20, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 10 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 14 at hy
    change 2 ≤ 14*14+y*y at hL
    change 14*14+y*y ≤ 266 at hU
    change Good 17 14 y
    by_cases h0 : y < 9
    · exact chkR_good' (L := 9) gsOK
        (show chkR 17 gs 14 0 [18, 16, 14, 15, 16, 18, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 9 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 15 at hy
    change 2 ≤ 15*15+y*y at hL
    change 15*15+y*y ≤ 266 at hU
    change Good 17 15 y
    by_cases h0 : y < 7
    · exact chkR_good' (L := 7) gsOK
        (show chkR 17 gs 15 0 [15, 16, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 7 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 16 at hy
    change 2 ≤ 16*16+y*y at hL
    change 16*16+y*y ≤ 266 at hU
    change Good 17 16 y
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR 17 gs 16 0 [16, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 4 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 148 at hU
    change Good 19 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 19 gs 1 1 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 148 at hU
    change Good 19 2 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 19 gs 2 0 [17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 3 at hy
    change 2 ≤ 3*3+y*y at hL
    change 3*3+y*y ≤ 148 at hU
    change Good 19 3 y
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR 19 gs 3 0 [23, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 4 at hy
    change 2 ≤ 4*4+y*y at hL
    change 4*4+y*y ≤ 148 at hU
    change Good 19 4 y
    by_cases h0 : y < 5
    · exact chkR_good' (L := 5) gsOK
        (show chkR 19 gs 4 0 [17, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 5 at hy
    change 2 ≤ 5*5+y*y at hL
    change 5*5+y*y ≤ 148 at hU
    change Good 19 5 y
    by_cases h0 : y < 6
    · exact chkR_good' (L := 6) gsOK
        (show chkR 19 gs 5 0 [15, 18, 18, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
