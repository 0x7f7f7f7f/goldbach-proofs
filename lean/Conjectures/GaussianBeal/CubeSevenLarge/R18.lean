import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList18 : List (Nat × Nat) := [(11, 71), (11, 72), (11, 73), (11, 74), (13, 1), (13, 2), (13, 3), (13, 4), (13, 5), (13, 6), (13, 7), (13, 8), (13, 9), (13, 10)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK18 : ∀ t ∈ rowList18, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 71 at hy
    change 2 ≤ 71*71+y*y at hL
    change 71*71+y*y ≤ 5612 at hU
    change Good 11 71 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 71 0 [15, 15, 15, 16, 15, 15, 18, 23, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 24
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 71 12 [15, 16, 15, 17, 14, 17, 18, 17, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 24 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 72 at hy
    change 2 ≤ 72*72+y*y at hL
    change 72*72+y*y ≤ 5612 at hU
    change Good 11 72 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(2215, 1351, 12, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 13
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 72 1 [15, 15, 16, 17, 16, 16, 16, 17, 17, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h13 : y < 21
    · exact chkR_good' (L := 8) gsOK
        (show chkR 11 gs 72 13 [16, 15, 17, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 21 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 73 at hy
    change 2 ≤ 73*73+y*y at hL
    change 73*73+y*y ≤ 5612 at hU
    change Good 11 73 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 73 0 [15, 17, 17, 15, 17, 16, 15, 17, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 17
    · exact chkR_good' (L := 5) gsOK
        (show chkR 11 gs 73 12 [15, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 17 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 74 at hy
    change 2 ≤ 74*74+y*y at hL
    change 74*74+y*y ≤ 5612 at hU
    change Good 11 74 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 74 0 [17, 16, 16, 15, 15, 15, 15, 15, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have hge : 12 ≤ y := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 1487 at hU
    change Good 13 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 13 gs 1 1 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 1487 at hU
    change Good 13 2 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 13 gs 2 0 [15, 16] = true by decide +kernel)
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
    change 3*3+y*y ≤ 1487 at hU
    change Good 13 3 y
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR 13 gs 3 0 [15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 4 at hy
    change 2 ≤ 4*4+y*y at hL
    change 4*4+y*y ≤ 1487 at hU
    change Good 13 4 y
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR 13 gs 4 0 [17, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h4 : y < 5
    · obtain rfl : y = 4 := by omega
      exact good_of_flags (n := 28) gsOK [(1335, 1367, 0, 4)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 5 at hy
    change 2 ≤ 5*5+y*y at hL
    change 5*5+y*y ≤ 1487 at hU
    change Good 13 5 y
    by_cases h0 : y < 6
    · exact chkR_good' (L := 6) gsOK
        (show chkR 13 gs 5 0 [21, 18, 15, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 6 at hy
    change 2 ≤ 6*6+y*y at hL
    change 6*6+y*y ≤ 1487 at hU
    change Good 13 6 y
    by_cases h0 : y < 7
    · exact chkR_good' (L := 7) gsOK
        (show chkR 13 gs 6 0 [17, 15, 15, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 7 at hy
    change 2 ≤ 7*7+y*y at hL
    change 7*7+y*y ≤ 1487 at hU
    change Good 13 7 y
    by_cases h0 : y < 8
    · exact chkR_good' (L := 8) gsOK
        (show chkR 13 gs 7 0 [19, 16, 17, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 8 at hy
    change 2 ≤ 8*8+y*y at hL
    change 8*8+y*y ≤ 1487 at hU
    change Good 13 8 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 8
    · exact chkR_good' (L := 7) gsOK
        (show chkR 13 gs 8 1 [17, 15, 14, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 9
    · obtain rfl : y = 8 := by omega
      exact good_of_flags (n := 28) gsOK [(1415, 1287, 0, -8), (1287, 1415, 0, 8)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 9 at hy
    change 2 ≤ 9*9+y*y at hL
    change 9*9+y*y ≤ 1487 at hU
    change Good 13 9 y
    by_cases h0 : y < 10
    · exact chkR_good' (L := 10) gsOK
        (show chkR 13 gs 9 0 [16, 15, 16, 17, 18, 16, 19, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 10 at hy
    change 2 ≤ 10*10+y*y at hL
    change 10*10+y*y ≤ 1487 at hU
    change Good 13 10 y
    by_cases h0 : y < 11
    · exact chkR_good' (L := 11) gsOK
        (show chkR 13 gs 10 0 [15, 17, 16, 15, 15, 16, 16, 15, 16, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
