import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList24 : List (Nat × Nat) := [(19, 6), (19, 7), (19, 8), (19, 9), (19, 10), (19, 11), (19, 12), (23, 1), (23, 2), (23, 3), (23, 4), (23, 5), (23, 6), (23, 7), (29, 1), (29, 2), (29, 3), (29, 4)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK24 : ∀ t ∈ rowList24, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 6 at hy
    change 2 ≤ 6*6+y*y at hL
    change 6*6+y*y ≤ 148 at hU
    change Good 19 6 y
    by_cases h0 : y < 7
    · exact chkR_good' (L := 7) gsOK
        (show chkR 19 gs 6 0 [16, 16, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 7 at hy
    change 2 ≤ 7*7+y*y at hL
    change 7*7+y*y ≤ 148 at hU
    change Good 19 7 y
    by_cases h0 : y < 8
    · exact chkR_good' (L := 8) gsOK
        (show chkR 19 gs 7 0 [17, 17, 16, 15, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 8 at hy
    change 2 ≤ 8*8+y*y at hL
    change 8*8+y*y ≤ 148 at hU
    change Good 19 8 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 8
    · exact chkR_good' (L := 7) gsOK
        (show chkR 19 gs 8 1 [16, 15, 18, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 9
    · obtain rfl : y = 8 := by omega
      exact good_of_flags (n := 28) gsOK [(839, 839, -64, 0), (1863, 1863, 64, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 9 at hy
    change 2 ≤ 9*9+y*y at hL
    change 9*9+y*y ≤ 148 at hU
    change Good 19 9 y
    by_cases h0 : y < 9
    · exact chkR_good' (L := 9) gsOK
        (show chkR 19 gs 9 0 [16, 15, 14, 16, 19, 14, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 9 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 10 at hy
    change 2 ≤ 10*10+y*y at hL
    change 10*10+y*y ≤ 148 at hU
    change Good 19 10 y
    by_cases h0 : y < 7
    · exact chkR_good' (L := 7) gsOK
        (show chkR 19 gs 10 0 [15, 16, 15, 20, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 7 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 11 at hy
    change 2 ≤ 11*11+y*y at hL
    change 11*11+y*y ≤ 148 at hU
    change Good 19 11 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 19 gs 11 0 [19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h3 : y < 6
    · exact chkR_good' (L := 3) gsOK
        (show chkR 19 gs 11 3 [16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 6 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 12 at hy
    change 2 ≤ 12*12+y*y at hL
    change 12*12+y*y ≤ 148 at hU
    change Good 19 12 y
    by_cases h0 : y < 3
    · exact chkR_good' (L := 3) gsOK
        (show chkR 19 gs 12 0 [17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 3 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 62 at hU
    change Good 23 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · obtain rfl : y = 1 := by omega
      exact good_of_flags (n := 28) gsOK [(1353, 1353, 2, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 62 at hU
    change Good 23 2 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 23 gs 2 0 [17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0), (1383, 1351, 8, -8), (1351, 1383, 8, 8)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 3 at hy
    change 2 ≤ 3*3+y*y at hL
    change 3*3+y*y ≤ 62 at hU
    change Good 23 3 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1378, 1351, 9, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 4
    · exact chkR_good' (L := 3) gsOK
        (show chkR 23 gs 3 1 [16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 4 at hy
    change 2 ≤ 4*4+y*y at hL
    change 4*4+y*y ≤ 62 at hU
    change Good 23 4 y
    by_cases h0 : y < 5
    · exact chkR_good' (L := 5) gsOK
        (show chkR 23 gs 4 0 [14, 16, 16, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 5 at hy
    change 2 ≤ 5*5+y*y at hL
    change 5*5+y*y ≤ 62 at hU
    change Good 23 5 y
    by_cases h0 : y < 6
    · exact chkR_good' (L := 6) gsOK
        (show chkR 23 gs 5 0 [19, 16, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 6 at hy
    change 2 ≤ 6*6+y*y at hL
    change 6*6+y*y ≤ 62 at hU
    change Good 23 6 y
    by_cases h0 : y < 6
    · exact chkR_good' (L := 6) gsOK
        (show chkR 23 gs 6 0 [18, 15, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 6 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 7 at hy
    change 2 ≤ 7*7+y*y at hL
    change 7*7+y*y ≤ 62 at hU
    change Good 23 7 y
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR 23 gs 7 0 [15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 4 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 26 at hU
    change Good 29 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 29 gs 1 1 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 26 at hU
    change Good 29 2 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 29 gs 2 0 [17, 15] = true by decide +kernel)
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
    change 3*3+y*y ≤ 26 at hU
    change Good 29 3 y
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR 29 gs 3 0 [15, 16, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 4 at hy
    change 2 ≤ 4*4+y*y at hL
    change 4*4+y*y ≤ 26 at hU
    change Good 29 4 y
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR 29 gs 4 0 [17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 4 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega

end GCL
