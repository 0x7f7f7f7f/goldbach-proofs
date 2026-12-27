import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL0 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83]

set_option maxHeartbeats 0 in
theorem rowsOK0 : ∀ t ∈ rowsL0, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 0
    intro y hy hN
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_lo (by norm_num)
    exfalso
    omega
  · -- row 1
    intro y hy hN
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_lo (by norm_num)
    by_cases h1 : y < 2
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 1 1 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 2
    intro y hy hN
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 2 0 [16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · -- row 3
    intro y hy hN
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 3 0 [16, 15, 18, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 4
    intro y hy hN
    by_cases h0 : y < 4
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 4 0 [15, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h4 : y < 5
    · obtain rfl : y = 4 := by omega
      exact good_of_flags (n := 19) gsOK [(1343, 1343, -2, 0), (1343, 1359, 0, 2), (1359, 1359, 2, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · -- row 5
    intro y hy hN
    by_cases h0 : y < 6
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 5 0 [14, 16, 19, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 6
    intro y hy hN
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 14) gsOK [(895, 1351, -76, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 7
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 6 1 [14, 15, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 7
    intro y hy hN
    by_cases h0 : y < 8
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 7 0 [19, 15, 15, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 8
    intro y hy hN
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 16) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 9
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 8 1 [17, 17, 18, 17, 18, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 9
    intro y hy hN
    by_cases h0 : y < 10
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 9 0 [19, 14, 17, 18, 14, 16, 16, 15, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 10
    intro y hy hN
    by_cases h0 : y < 11
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 10 0 [17, 15, 14, 21, 18, 14, 17, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 11
    intro y hy hN
    by_cases h0 : y < 2
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 11 0 [16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h2 : y < 3
    · obtain rfl : y = 2 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h3 : y < 12
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 11 3 [16, 15, 16, 16, 19, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 12
    intro y hy hN
    by_cases h0 : y < 13
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 12 0 [19, 16, 17, 17, 17, 16, 14, 15, 18, 14, 20, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 13
    intro y hy hN
    by_cases h0 : y < 14
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 13 0 [21, 14, 16, 16, 16, 15, 17, 20, 16, 15, 22, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 14
    intro y hy hN
    by_cases h0 : y < 15
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 14 0 [17, 19, 17, 16, 16, 15, 16, 16, 17, 17, 17, 16, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 15
    intro y hy hN
    by_cases h0 : y < 16
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 15 0 [17, 14, 14, 16, 17, 17, 17, 18, 15, 16, 17, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 16
    intro y hy hN
    by_cases h0 : y < 16
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 16 0 [14, 16, 16, 15, 14, 14, 15, 15, 15, 16, 15, 17, 15, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 17
    · obtain rfl : y = 16 := by omega
      exact good_of_flags (n := 17) gsOK [(1351, 1351, 0, 0), (1287, 1415, 0, 4)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · -- row 17
    intro y hy hN
    by_cases h0 : y < 18
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 17 0 [15, 15, 16, 16, 15, 15, 15, 16, 16, 15, 17, 16, 15, 14, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 18
    intro y hy hN
    by_cases h0 : y < 19
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 18 0 [16, 15, 17, 16, 16, 15, 17, 13, 17, 15, 15, 17, 17, 17, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 19
    intro y hy hN
    by_cases h0 : y < 20
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 19 0 [14, 16, 14, 16, 15, 15, 14, 16, 18, 15, 15, 16, 15, 17, 17, 15, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 20
    intro y hy hN
    by_cases h0 : y < 21
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 20 0 [17, 15, 16, 16, 16, 17, 17, 16, 15, 16, 16, 17, 15, 17, 16, 15, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 21
    intro y hy hN
    by_cases h0 : y < 22
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 21 0 [15, 15, 16, 15, 16, 16, 14, 14, 15, 16, 16, 14, 18, 14, 14, 15, 16, 18, 15, 18, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 22
    intro y hy hN
    by_cases h0 : y < 23
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 22 0 [16, 16, 16, 15, 15, 16, 15, 16, 16, 13, 13, 15, 14, 16, 13, 16, 18, 15, 17, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 23
    intro y hy hN
    by_cases h0 : y < 24
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 23 0 [17, 15, 13, 15, 15, 15, 17, 15, 15, 17, 13, 16, 15, 17, 15, 14, 16, 15, 15, 17, 17, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 24
    intro y hy hN
    by_cases h0 : y < 25
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 24 0 [17, 15, 19, 18, 15, 19, 17, 16, 16, 16, 15, 15, 16, 14, 15, 15, 16, 16, 16, 16, 16, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 25
    intro y hy hN
    by_cases h0 : y < 26
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 25 0 [20, 16, 16, 15, 16, 14, 16, 22, 17, 17, 15, 14, 16, 16, 15, 15, 16, 17, 16, 14, 16, 17, 19, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 26
    intro y hy hN
    by_cases h0 : y < 18
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 26 0 [19, 16, 16, 16, 18, 15, 17, 14, 15, 18, 16, 17, 15, 17, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h18 : y < 19
    · obtain rfl : y = 18 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h19 : y < 27
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 26 19 [17, 15, 17, 15, 14, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 27
    intro y hy hN
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 19) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 28
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 27 1 [16, 16, 16, 17, 17, 15, 15, 15, 15, 17, 16, 17, 15, 16, 16, 15, 18, 19, 15, 15, 16, 16, 17, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 28
    intro y hy hN
    by_cases h0 : y < 29
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 28 0 [18, 18, 15, 15, 15, 15, 16, 16, 17, 19, 15, 16, 16, 15, 14, 16, 18, 15, 15, 14, 15, 18, 16, 15, 14, 15, 17, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 29
    intro y hy hN
    by_cases h0 : y < 30
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 29 0 [19, 16, 15, 17, 17, 16, 16, 17, 16, 15, 16, 15, 15, 16, 16, 15, 23, 15, 19, 16, 16, 14, 17, 16, 15, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 30
    intro y hy hN
    by_cases h0 : y < 31
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 30 0 [15, 14, 16, 15, 19, 18, 15, 19, 15, 15, 16, 17, 16, 16, 18, 17, 15, 15, 19, 15, 15, 15, 16, 17, 15, 16, 16, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 31
    intro y hy hN
    by_cases h0 : y < 32
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 31 0 [17, 16, 15, 18, 17, 15, 15, 15, 16, 16, 17, 16, 15, 17, 15, 17, 15, 15, 15, 15, 16, 15, 15, 17, 16, 15, 14, 17, 14, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 32
    intro y hy hN
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 15) gsOK [(1223, 1351, -4, 0), (1479, 1351, 4, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 32
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 32 1 [19, 14, 15, 16, 16, 16, 16, 16, 16, 16, 15, 14, 14, 18, 15, 17, 15, 16, 14, 15, 15, 17, 15, 15, 15, 15, 17, 15, 18, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h32 : y < 33
    · obtain rfl : y = 32 := by omega
      exact good_of_flags (n := 17) gsOK [(1223, 1479, 0, 4)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · -- row 33
    intro y hy hN
    by_cases h0 : y < 34
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 33 0 [15, 15, 15, 18, 14, 15, 15, 14, 17, 14, 15, 15, 17, 14, 16, 15, 18, 17, 17, 16, 15, 15, 14, 14, 15, 16, 15, 15, 19, 16, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 34
    intro y hy hN
    by_cases h0 : y < 13
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 34 0 [14, 16, 15, 18, 15, 17, 16, 16, 18, 14, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h13 : y < 14
    · obtain rfl : y = 13 := by omega
      exact good_of_flags (n := 17) gsOK [(1938, 2160, 23, 15)]
        (by decide +kernel) (by decide +kernel)
    by_cases h14 : y < 35
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 34 14 [15, 16, 15, 17, 16, 15, 15, 15, 16, 17, 16, 17, 15, 15, 15, 15, 16, 15, 16, 17, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 35
    intro y hy hN
    by_cases h0 : y < 36
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 35 0 [16, 15, 15, 17, 16, 16, 18, 15, 15, 16, 16, 17, 15, 18, 20, 14, 15, 17, 15, 15, 14, 17, 15, 14, 18, 16, 14, 16, 16, 14, 15, 17, 14, 18, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 36
    intro y hy hN
    by_cases h0 : y < 37
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 36 0 [19, 17, 16, 15, 16, 15, 16, 16, 14, 18, 15, 16, 16, 15, 15, 16, 16, 15, 15, 14, 15, 17, 16, 14, 14, 17, 16, 14, 16, 17, 16, 16, 16, 18, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 37
    intro y hy hN
    by_cases h0 : y < 38
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 37 0 [20, 17, 17, 16, 15, 16, 17, 17, 15, 14, 15, 17, 18, 15, 17, 15, 15, 16, 16, 14, 17, 14, 14, 16, 15, 14, 16, 18, 15, 15, 18, 18, 16, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 38
    intro y hy hN
    by_cases h0 : y < 39
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 38 0 [16, 16, 14, 15, 14, 16, 15, 18, 15, 15, 14, 16, 15, 15, 16, 14, 15, 15, 17, 15, 15, 16, 16, 16, 15, 14, 17, 17, 15, 15, 17, 17, 15, 18, 15, 14, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 39
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 39 0 [16, 15, 19, 17, 15, 16, 15, 15, 14, 16, 14, 17, 16, 14, 15, 16, 17, 15, 15, 15, 17, 14, 16, 16, 15, 16, 15, 16, 16, 18, 15, 15, 23, 17, 15, 16, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 40
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 40 0 [19, 14, 15, 16, 15, 14, 15, 16, 15, 15, 16, 21, 16, 17, 15, 15, 15, 17, 17, 15, 17, 15, 15, 19, 17, 17, 17, 19, 16, 14, 17, 18, 15, 16, 15, 16, 14, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 41
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 40 40 [14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 41
    intro y hy hN
    by_cases h0 : y < 38
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 41 0 [15, 17, 16, 17, 19, 16, 16, 16, 15, 16, 15, 15, 17, 15, 15, 16, 15, 14, 15, 15, 14, 14, 17, 16, 17, 15, 15, 16, 16, 15, 16, 14, 15, 18, 15, 14, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h38 : y < 39
    · obtain rfl : y = 38 := by omega
      exact good_of_flags (n := 15) gsOK [(1380, 1073, -3, -4)]
        (by decide +kernel) (by decide +kernel)
    by_cases h39 : y < 42
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 41 39 [15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 42
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 42 0 [17, 20, 16, 17, 15, 16, 16, 15, 14, 17, 16, 15, 16, 15, 17, 16, 16, 21, 18, 13, 17, 16, 16, 18, 17, 15, 18, 14, 14, 14, 15, 14, 16, 14, 15, 16, 19, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 43
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 42 40 [16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 43
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 43 0 [17, 14, 17, 17, 16, 16, 16, 14, 17, 15, 15, 15, 17, 18, 15, 15, 17, 18, 16, 15, 14, 16, 14, 16, 14, 15, 15, 15, 16, 16, 15, 19, 14, 15, 15, 17, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 44
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 43 40 [15, 18, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 44
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 44 0 [25, 14, 16, 14, 16, 15, 15, 16, 17, 17, 15, 15, 14, 15, 16, 14, 14, 16, 15, 15, 15, 15, 15, 15, 17, 16, 16, 17, 17, 16, 14, 14, 16, 17, 18, 15, 20, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 45
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 44 40 [15, 16, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 45
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 45 0 [14, 14, 15, 17, 16, 14, 16, 15, 14, 17, 18, 17, 14, 16, 16, 15, 16, 15, 15, 14, 14, 16, 16, 15, 17, 17, 14, 16, 15, 16, 19, 15, 15, 14, 14, 16, 20, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 46
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 45 40 [16, 15, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 46
    intro y hy hN
    by_cases h0 : y < 9
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 46 0 [18, 15, 14, 15, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h9 : y < 10
    · obtain rfl : y = 9 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h10 : y < 47
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 46 10 [18, 16, 15, 21, 15, 16, 17, 15, 17, 14, 18, 16, 15, 14, 14, 16, 15, 20, 16, 18, 19, 15, 20, 16, 15, 17, 18, 14, 16, 15, 15, 16, 18, 17, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 47
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 47 0 [18, 16, 19, 15, 16, 14, 20, 15, 15, 15, 15, 19, 18, 16, 16, 17, 18, 15, 15, 15, 15, 14, 14, 17, 15, 15, 14, 17, 15, 16, 15, 15, 17, 13, 14, 15, 14, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 48
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 47 40 [18, 15, 15, 16, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 48
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 48 0 [19, 17, 17, 16, 17, 16, 16, 15, 15, 15, 15, 18, 17, 15, 16, 17, 15, 15, 18, 17, 16, 16, 16, 16, 15, 16, 15, 16, 15, 15, 19, 20, 15, 15, 16, 16, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 49
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 48 40 [17, 17, 16, 14, 15, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 49
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 49 0 [16, 17, 15, 16, 16, 15, 15, 17, 16, 16, 15, 16, 15, 16, 15, 16, 14, 15, 18, 17, 15, 17, 17, 15, 18, 18, 17, 16, 15, 15, 18, 14, 15, 17, 14, 16, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 50
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 49 40 [17, 16, 20, 16, 16, 15, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 50
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 50 0 [15, 15, 16, 18, 18, 16, 14, 16, 16, 14, 15, 17, 16, 16, 16, 15, 15, 17, 16, 16, 17, 17, 20, 17, 15, 16, 16, 17, 16, 16, 16, 17, 18, 16, 14, 16, 14, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 51
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 50 40 [17, 17, 17, 14, 16, 17, 14, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 51
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 51 0 [21, 18, 16, 15, 16, 15, 16, 15, 15, 18, 16, 15, 15, 16, 14, 16, 15, 16, 16, 16, 15, 15, 15, 16, 16, 17, 19, 15, 16, 16, 17, 17, 13, 14, 17, 16, 17, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 52
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 51 40 [17, 16, 14, 15, 17, 18, 16, 16, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 52
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 52 0 [23, 17, 18, 16, 17, 15, 16, 15, 18, 18, 16, 16, 16, 15, 15, 17, 17, 16, 15, 15, 15, 16, 16, 16, 16, 17, 16, 16, 17, 14, 17, 14, 16, 17, 18, 16, 16, 16, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 47
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 52 40 [16, 16, 15, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h47 : y < 48
    · obtain rfl : y = 47 := by omega
      exact good_of_flags (n := 16) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h48 : y < 53
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 52 48 [17, 17, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 53
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 53 0 [16, 16, 18, 15, 17, 16, 16, 16, 15, 18, 16, 14, 18, 16, 17, 14, 16, 15, 17, 14, 17, 18, 17, 14, 15, 15, 15, 15, 15, 16, 14, 14, 15, 16, 15, 17, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 54
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 53 40 [15, 17, 15, 15, 14, 16, 15, 16, 16, 15, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 54
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 54 0 [19, 16, 17, 16, 14, 17, 15, 20, 15, 18, 17, 13, 17, 19, 15, 17, 17, 17, 15, 15, 16, 15, 15, 14, 16, 16, 16, 16, 14, 16, 15, 17, 16, 19, 15, 16, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 54
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 54 40 [17, 16, 16, 14, 19, 20, 14, 16, 15, 17, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h54 : y < 55
    · obtain rfl : y = 54 := by omega
      exact good_of_flags (n := 17) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · -- row 55
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 55 0 [21, 16, 16, 16, 16, 16, 17, 14, 17, 14, 16, 15, 14, 16, 16, 15, 15, 15, 17, 16, 17, 16, 14, 20, 15, 16, 15, 16, 18, 15, 15, 16, 15, 15, 16, 16, 18, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 56
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 55 40 [15, 18, 17, 17, 16, 15, 14, 18, 15, 15, 13, 18, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 56
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 56 0 [17, 14, 14, 15, 15, 14, 18, 16, 16, 17, 13, 14, 15, 15, 16, 15, 16, 18, 16, 15, 16, 15, 14, 17, 17, 15, 16, 16, 15, 16, 15, 16, 19, 18, 17, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 57
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 56 40 [19, 15, 17, 16, 16, 14, 15, 17, 14, 18, 17, 15, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 57
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 57 0 [15, 16, 16, 15, 16, 15, 15, 15, 17, 14, 14, 16, 15, 16, 15, 16, 15, 17, 16, 16, 15, 16, 15, 15, 14, 15, 15, 15, 15, 15, 18, 17, 17, 14, 15, 17, 18, 15, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 58
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 57 40 [18, 15, 21, 15, 18, 17, 15, 15, 17, 16, 18, 15, 16, 15, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 58
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 58 0 [16, 14, 16, 18, 14, 20, 15, 16, 16, 17, 17, 16, 18, 16, 16, 16, 14, 15, 15, 19, 16, 14, 17, 17, 15, 17, 14, 15, 18, 15, 18, 16, 18, 15, 15, 18, 17, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 59
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 58 40 [14, 16, 16, 16, 14, 15, 16, 16, 17, 17, 15, 16, 13, 15, 16, 14, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 59
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 59 0 [17, 18, 17, 16, 16, 15, 15, 15, 15, 16, 15, 15, 15, 15, 15, 14, 14, 15, 17, 17, 17, 18, 16, 17, 15, 17, 15, 15, 15, 17, 17, 16, 13, 16, 21, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 60
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 59 40 [18, 15, 14, 15, 18, 15, 13, 16, 19, 14, 17, 16, 16, 17, 18, 15, 17, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 60
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 60 0 [18, 14, 16, 17, 17, 16, 18, 14, 21, 17, 18, 15, 15, 14, 17, 17, 16, 16, 15, 16, 16, 16, 19, 15, 16, 15, 16, 16, 15, 16, 15, 15, 15, 15, 15, 17, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 61
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 60 40 [14, 15, 15, 15, 16, 15, 14, 16, 15, 16, 15, 15, 15, 17, 16, 17, 14, 17, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 61
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 61 0 [18, 15, 16, 16, 14, 14, 15, 15, 16, 17, 16, 16, 16, 15, 16, 17, 15, 15, 16, 15, 15, 17, 18, 17, 15, 17, 15, 15, 15, 15, 16, 15, 17, 16, 14, 14, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 62
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 61 40 [16, 16, 14, 16, 15, 14, 15, 16, 16, 14, 16, 15, 16, 14, 14, 16, 15, 16, 17, 18, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 62
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 62 0 [15, 16, 16, 15, 16, 16, 15, 16, 16, 15, 16, 15, 15, 18, 17, 16, 15, 16, 16, 17, 16, 15, 15, 14, 15, 16, 15, 15, 14, 16, 14, 16, 16, 18, 16, 15, 15, 21, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 63
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 62 40 [16, 17, 16, 15, 16, 15, 15, 16, 14, 16, 16, 22, 16, 18, 15, 15, 16, 16, 15, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 63
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 63 0 [15, 16, 15, 15, 14, 14, 18, 17, 15, 17, 15, 15, 15, 15, 16, 16, 17, 15, 18, 17, 16, 16, 16, 14, 15, 16, 15, 15, 15, 16, 16, 16, 14, 15, 15, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 64
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 63 40 [16, 15, 18, 15, 15, 16, 16, 16, 16, 15, 16, 18, 17, 16, 16, 16, 17, 15, 15, 16, 18, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 64
    intro y hy hN
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 19) gsOK [(1095, 1095, -4, -4), (1351, 1351, 0, 0), (1095, 1607, -4, 4)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 41
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 64 1 [16, 14, 17, 17, 16, 15, 15, 17, 14, 18, 15, 15, 14, 16, 17, 15, 15, 15, 15, 16, 14, 16, 14, 16, 17, 13, 15, 14, 16, 16, 15, 16, 17, 18, 14, 18, 17, 21, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h41 : y < 64
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 64 41 [16, 16, 16, 14, 15, 18, 21, 16, 16, 15, 15, 16, 18, 16, 16, 17, 16, 16, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h64 : y < 65
    · obtain rfl : y = 64 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 839, -4, -4), (1863, 1351, 4, -4)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · -- row 65
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 65 0 [15, 14, 15, 15, 17, 15, 17, 14, 16, 18, 15, 16, 16, 17, 18, 15, 18, 15, 16, 15, 18, 16, 15, 15, 16, 16, 17, 17, 13, 15, 16, 16, 17, 14, 14, 16, 14, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 66
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 65 40 [15, 16, 16, 14, 15, 15, 15, 17, 16, 15, 16, 14, 18, 15, 16, 15, 17, 20, 15, 16, 15, 14, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 66
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 66 0 [19, 15, 16, 18, 15, 14, 14, 16, 16, 17, 14, 17, 17, 14, 15, 17, 16, 16, 14, 16, 15, 15, 15, 16, 17, 15, 15, 20, 16, 15, 15, 16, 16, 18, 16, 17, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 67
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 66 40 [17, 18, 16, 16, 18, 20, 15, 16, 18, 16, 16, 14, 16, 16, 16, 16, 15, 16, 16, 16, 16, 14, 14, 15, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 67
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 67 0 [15, 16, 14, 15, 17, 14, 18, 16, 16, 16, 15, 13, 14, 17, 18, 16, 16, 15, 17, 15, 22, 14, 15, 15, 16, 16, 19, 15, 16, 15, 20, 16, 15, 16, 17, 18, 18, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 68
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 67 40 [17, 16, 16, 15, 16, 14, 15, 17, 15, 13, 14, 17, 15, 17, 15, 16, 16, 16, 16, 15, 15, 14, 15, 15, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 68
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 68 0 [19, 15, 15, 16, 16, 16, 14, 17, 14, 15, 18, 15, 17, 16, 20, 17, 16, 18, 14, 15, 16, 15, 17, 17, 16, 15, 14, 19, 13, 17, 15, 15, 16, 16, 15, 15, 17, 18, 14, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 69
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 68 40 [15, 14, 15, 15, 16, 16, 15, 16, 16, 16, 14, 16, 16, 15, 16, 14, 17, 17, 17, 17, 18, 15, 17, 16, 17, 14, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 69
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 69 0 [23, 15, 16, 16, 16, 15, 17, 15, 14, 16, 14, 18, 16, 17, 16, 14, 14, 15, 16, 15, 16, 16, 15, 15, 17, 17, 15, 15, 17, 15, 15, 14, 17, 14, 15, 15, 17, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 70
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 69 40 [15, 15, 15, 15, 14, 14, 16, 16, 18, 16, 15, 16, 15, 14, 17, 16, 15, 17, 16, 19, 15, 15, 14, 16, 15, 17, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 70
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 70 0 [17, 15, 15, 17, 14, 15, 15, 14, 16, 17, 18, 16, 14, 17, 16, 16, 16, 16, 15, 14, 17, 17, 16, 16, 15, 16, 15, 16, 18, 15, 14, 15, 15, 17, 15, 17, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 71
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 70 40 [16, 16, 16, 17, 16, 17, 15, 16, 15, 15, 15, 16, 17, 16, 16, 16, 17, 15, 14, 18, 15, 20, 16, 17, 15, 14, 17, 18, 16, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 71
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 71 0 [13, 15, 16, 20, 15, 14, 15, 16, 16, 17, 17, 15, 15, 18, 16, 15, 17, 16, 15, 14, 20, 16, 16, 14, 16, 15, 16, 20, 15, 15, 16, 16, 15, 15, 14, 17, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 72
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 71 40 [18, 16, 17, 15, 15, 15, 15, 17, 15, 16, 16, 17, 16, 15, 14, 16, 15, 15, 18, 15, 16, 15, 16, 15, 19, 15, 15, 15, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 72
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 72 0 [19, 16, 16, 15, 19, 14, 14, 15, 16, 16, 17, 15, 15, 14, 17, 17, 15, 15, 15, 15, 16, 15, 16, 15, 16, 15, 16, 15, 15, 16, 17, 16, 16, 15, 15, 19, 16, 20, 16, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 73
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 72 40 [17, 16, 15, 14, 16, 19, 15, 16, 14, 16, 21, 17, 15, 15, 16, 15, 13, 17, 18, 16, 17, 15, 15, 17, 17, 15, 15, 19, 16, 15, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 73
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 73 0 [17, 17, 16, 16, 19, 15, 16, 15, 16, 19, 16, 15, 16, 16, 14, 15, 15, 15, 16, 17, 16, 18, 15, 16, 16, 18, 15, 14, 16, 15, 17, 17, 15, 17, 14, 16, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 74
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 73 40 [18, 17, 15, 18, 14, 18, 17, 16, 16, 16, 16, 16, 15, 16, 18, 16, 16, 15, 15, 14, 14, 16, 16, 21, 14, 14, 14, 16, 16, 16, 14, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 74
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 74 0 [17, 16, 16, 16, 16, 15, 16, 19, 16, 16, 17, 14, 16, 14, 18, 15, 16, 15, 16, 16, 15, 15, 16, 15, 15, 15, 16, 17, 14, 17, 16, 18, 14, 15, 16, 16, 15, 14, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 75
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 74 40 [16, 14, 17, 17, 17, 15, 17, 15, 14, 16, 16, 17, 16, 17, 16, 17, 17, 15, 16, 15, 15, 15, 17, 16, 18, 16, 14, 17, 15, 15, 15, 18, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 75
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 75 0 [17, 17, 16, 17, 16, 16, 15, 17, 16, 17, 17, 15, 17, 15, 15, 15, 13, 15, 17, 17, 16, 16, 16, 15, 16, 14, 15, 17, 16, 16, 16, 15, 15, 15, 16, 19, 14, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 76
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 75 40 [15, 17, 15, 15, 16, 14, 16, 16, 16, 14, 15, 18, 16, 15, 18, 16, 14, 16, 15, 15, 18, 17, 15, 16, 16, 16, 14, 16, 17, 16, 16, 16, 19, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 76
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 76 0 [16, 14, 15, 16, 19, 16, 14, 14, 14, 16, 18, 14, 17, 16, 15, 17, 16, 15, 15, 15, 16, 17, 15, 14, 15, 16, 16, 14, 16, 16, 18, 16, 15, 15, 15, 15, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 77
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 76 40 [16, 16, 14, 17, 15, 15, 16, 15, 15, 18, 15, 16, 15, 14, 15, 15, 16, 15, 18, 16, 14, 16, 14, 14, 15, 17, 17, 15, 15, 16, 16, 15, 15, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 77
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 77 0 [14, 14, 17, 15, 16, 14, 16, 15, 17, 16, 14, 21, 15, 14, 15, 16, 18, 16, 15, 15, 15, 17, 14, 16, 16, 17, 17, 15, 18, 16, 16, 17, 16, 16, 16, 17, 18, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 78
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 77 40 [17, 18, 15, 15, 15, 18, 15, 16, 14, 15, 16, 15, 15, 17, 17, 16, 16, 15, 16, 15, 15, 15, 15, 16, 17, 16, 17, 16, 18, 18, 15, 15, 16, 18, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 78
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 78 0 [15, 14, 15, 16, 16, 15, 16, 15, 14, 15, 17, 15, 14, 16, 15, 17, 16, 15, 15, 15, 15, 16, 15, 16, 16, 16, 16, 17, 15, 18, 18, 15, 17, 16, 17, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 79
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 78 40 [16, 15, 17, 17, 16, 16, 14, 17, 15, 17, 17, 17, 19, 16, 15, 14, 15, 15, 14, 18, 16, 20, 15, 15, 14, 15, 17, 14, 15, 18, 15, 15, 14, 15, 18, 16, 14, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 79
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 79 0 [16, 15, 19, 16, 16, 14, 16, 16, 15, 16, 15, 14, 15, 16, 17, 16, 16, 16, 16, 15, 16, 14, 15, 19, 15, 15, 15, 14, 17, 17, 15, 17, 16, 15, 15, 15, 17, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 79 40 [18, 16, 16, 17, 16, 16, 18, 15, 15, 16, 15, 17, 18, 16, 16, 16, 15, 15, 16, 16, 14, 17, 17, 15, 16, 16, 14, 16, 16, 14, 15, 17, 16, 15, 16, 15, 17, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 80
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 80 0 [16, 19, 17, 16, 17, 15, 16, 16, 18, 15, 15, 15, 17, 17, 16, 15, 15, 16, 15, 13, 16, 19, 17, 14, 19, 17, 15, 16, 15, 16, 16, 14, 17, 16, 16, 15, 16, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 80 40 [16, 18, 17, 15, 16, 21, 15, 15, 15, 18, 14, 15, 15, 15, 18, 15, 16, 16, 16, 16, 16, 15, 17, 15, 15, 17, 16, 16, 16, 15, 14, 16, 16, 16, 21, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 81
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 80 80 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 81
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 81 0 [17, 17, 14, 16, 18, 17, 16, 17, 15, 16, 15, 15, 15, 15, 15, 16, 16, 14, 16, 14, 15, 15, 17, 16, 15, 16, 15, 15, 14, 16, 15, 15, 15, 15, 15, 15, 16, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 81 40 [16, 18, 18, 14, 14, 15, 15, 17, 16, 17, 17, 16, 18, 15, 17, 16, 20, 16, 16, 17, 17, 14, 15, 15, 16, 16, 15, 17, 15, 15, 15, 18, 16, 19, 15, 17, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 82
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 81 80 [15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 82
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 82 0 [16, 17, 15, 15, 16, 15, 15, 15, 16, 15, 17, 15, 15, 17, 16, 15, 15, 17, 15, 16, 18, 15, 16, 15, 18, 15, 17, 16, 17, 14, 15, 15, 15, 16, 16, 15, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 82 40 [15, 14, 16, 17, 17, 16, 15, 15, 14, 16, 15, 17, 16, 15, 15, 15, 15, 16, 15, 15, 18, 16, 16, 16, 14, 15, 16, 14, 14, 15, 15, 19, 16, 16, 16, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 83
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 82 80 [17, 13, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 83
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 83 0 [17, 16, 17, 19, 15, 15, 17, 16, 14, 16, 15, 16, 17, 16, 16, 15, 15, 17, 18, 15, 15, 15, 16, 17, 15, 19, 16, 16, 17, 15, 16, 16, 20, 16, 19, 15, 16, 18, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 83 40 [16, 15, 17, 14, 16, 16, 18, 14, 18, 14, 17, 15, 15, 15, 15, 16, 16, 14, 15, 16, 15, 14, 15, 17, 16, 20, 15, 17, 18, 15, 14, 21, 18, 15, 16, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 84
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 83 80 [17, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
