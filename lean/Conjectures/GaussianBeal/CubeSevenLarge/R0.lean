import Conjectures.GaussianBeal.CubeSevenLarge.Gates

namespace GCL

def rowList0 : List (Nat × Nat) := [(11, 1), (11, 2), (11, 3), (11, 4), (11, 5), (11, 6), (11, 7), (11, 8), (11, 9), (11, 10), (11, 11), (11, 12), (11, 13), (11, 14), (11, 15)]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rowsOK0 : ∀ t ∈ rowList0, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · intro y hy hL hU
    change y ≤ 1 at hy
    change 2 ≤ 1*1+y*y at hL
    change 1*1+y*y ≤ 5612 at hU
    change Good 11 1 y
    have hy0 : 1 ≤ y := by
      by_contra! h
      have h0 : y = 0 := by omega
      subst y
      norm_num at hL
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 11 gs 1 1 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 2 at hy
    change 2 ≤ 2*2+y*y at hL
    change 2*2+y*y ≤ 5612 at hU
    change Good 11 2 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1353, 1349, 1, -1), (1353, 1353, 1, 1)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR 11 gs 2 1 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1347, 1347, -2, 0), (1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 3 at hy
    change 2 ≤ 3*3+y*y at hL
    change 3*3+y*y ≤ 5612 at hU
    change Good 11 3 y
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR 11 gs 3 0 [17, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 4 at hy
    change 2 ≤ 4*4+y*y at hL
    change 4*4+y*y ≤ 5612 at hU
    change Good 11 4 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1359, 1351, 2, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 3
    · exact chkR_good' (L := 2) gsOK
        (show chkR 11 gs 4 1 [15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h3 : y < 4
    · obtain rfl : y = 3 := by omega
      exact good_of_flags (n := 28) gsOK [(1353, 1340, -1, -2)]
        (by decide +kernel) (by decide +kernel)
    by_cases h4 : y < 5
    · exact chkR_good' (L := 1) gsOK
        (show chkR 11 gs 4 4 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 5 at hy
    change 2 ≤ 5*5+y*y at hL
    change 5*5+y*y ≤ 5612 at hU
    change Good 11 5 y
    by_cases h0 : y < 6
    · exact chkR_good' (L := 6) gsOK
        (show chkR 11 gs 5 0 [15, 14, 16, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 6 at hy
    change 2 ≤ 6*6+y*y at hL
    change 6*6+y*y ≤ 5612 at hU
    change Good 11 6 y
    by_cases h0 : y < 7
    · exact chkR_good' (L := 7) gsOK
        (show chkR 11 gs 6 0 [21, 16, 15, 16, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 7 at hy
    change 2 ≤ 7*7+y*y at hL
    change 7*7+y*y ≤ 5612 at hU
    change Good 11 7 y
    by_cases h0 : y < 8
    · exact chkR_good' (L := 8) gsOK
        (show chkR 11 gs 7 0 [16, 17, 14, 18, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 8 at hy
    change 2 ≤ 8*8+y*y at hL
    change 8*8+y*y ≤ 5612 at hU
    change Good 11 8 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 8
    · exact chkR_good' (L := 7) gsOK
        (show chkR 11 gs 8 1 [16, 16, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h8 : y < 9
    · obtain rfl : y = 8 := by omega
      exact good_of_flags (n := 28) gsOK [(1319, 1319, -4, 0), (1383, 1319, 0, -4), (1319, 1383, 0, 4)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 9 at hy
    change 2 ≤ 9*9+y*y at hL
    change 9*9+y*y ≤ 5612 at hU
    change Good 11 9 y
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 28) gsOK [(1405, 1351, 6, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 10
    · exact chkR_good' (L := 9) gsOK
        (show chkR 11 gs 9 1 [15, 19, 15, 17, 16, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 10 at hy
    change 2 ≤ 10*10+y*y at hL
    change 10*10+y*y ≤ 5612 at hU
    change Good 11 10 y
    by_cases h0 : y < 11
    · exact chkR_good' (L := 11) gsOK
        (show chkR 11 gs 10 0 [18, 16, 15, 15, 17, 16, 17, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 11 at hy
    change 2 ≤ 11*11+y*y at hL
    change 11*11+y*y ≤ 5612 at hU
    change Good 11 11 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 11 gs 11 0 [17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h3 : y < 12
    · exact chkR_good' (L := 9) gsOK
        (show chkR 11 gs 11 3 [17, 15, 15, 15, 16, 15, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 12 at hy
    change 2 ≤ 12*12+y*y at hL
    change 12*12+y*y ≤ 5612 at hU
    change Good 11 12 y
    by_cases h0 : y < 5
    · exact chkR_good' (L := 5) gsOK
        (show chkR 11 gs 12 0 [18, 18, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h5 : y < 6
    · obtain rfl : y = 5 := by omega
      exact good_of_flags (n := 28) gsOK [(1397, 1342, 3, -2)]
        (by decide +kernel) (by decide +kernel)
    by_cases h6 : y < 13
    · exact chkR_good' (L := 7) gsOK
        (show chkR 11 gs 12 6 [16, 16, 16, 19, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 13 at hy
    change 2 ≤ 13*13+y*y at hL
    change 13*13+y*y ≤ 5612 at hU
    change Good 11 13 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 13 0 [19, 15, 16, 17, 18, 15, 16, 17, 17, 16, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 14
    · exact chkR_good' (L := 2) gsOK
        (show chkR 11 gs 13 12 [16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 14 at hy
    change 2 ≤ 14*14+y*y at hL
    change 14*14+y*y ≤ 5612 at hU
    change Good 11 14 y
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR 11 gs 14 0 [17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 28) gsOK [(1299, 1315, -4, -2)]
        (by decide +kernel) (by decide +kernel)
    by_cases h3 : y < 15
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 14 3 [16, 15, 16, 17, 15, 16, 16, 15, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · intro y hy hL hU
    change y ≤ 15 at hy
    change 2 ≤ 15*15+y*y at hL
    change 15*15+y*y ≤ 5612 at hU
    change Good 11 15 y
    by_cases h0 : y < 12
    · exact chkR_good' (L := 12) gsOK
        (show chkR 11 gs 15 0 [14, 16, 17, 16, 15, 15, 16, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h12 : y < 16
    · exact chkR_good' (L := 4) gsOK
        (show chkR 11 gs 15 12 [17, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end GCL
