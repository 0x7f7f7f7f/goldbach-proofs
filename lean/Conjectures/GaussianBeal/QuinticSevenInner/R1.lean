import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL1 : List Nat := [84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121]

set_option maxHeartbeats 0 in
theorem rowsOK1 : ∀ t ∈ rowsL1, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 84
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 84 0 [19, 15, 14, 16, 16, 17, 18, 16, 14, 16, 16, 15, 16, 16, 18, 14, 16, 15, 16, 15, 16, 16, 17, 16, 15, 15, 18, 17, 15, 14, 15, 20, 18, 14, 18, 17, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 84 40 [15, 15, 17, 17, 16, 16, 14, 16, 17, 17, 17, 15, 15, 18, 16, 14, 16, 15, 16, 14, 16, 17, 14, 16, 14, 14, 15, 15, 14, 19, 15, 14, 16, 15, 15, 16, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 85
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 84 80 [15, 15, 16, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 85
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 85 0 [19, 14, 17, 17, 15, 17, 16, 15, 16, 14, 17, 16, 15, 17, 16, 14, 15, 15, 17, 17, 15, 15, 15, 17, 15, 15, 15, 14, 15, 17, 15, 15, 16, 14, 17, 16, 16, 22, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 85 40 [15, 18, 15, 18, 16, 17, 16, 19, 15, 15, 17, 19, 21, 16, 16, 15, 16, 16, 15, 16, 16, 16, 16, 15, 16, 14, 16, 15, 15, 16, 15, 16, 18, 16, 15, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 86
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 85 80 [15, 15, 17, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 86
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 86 0 [19, 18, 15, 15, 14, 16, 15, 15, 17, 16, 17, 15, 17, 17, 15, 15, 16, 15, 15, 16, 14, 15, 14, 18, 14, 13, 15, 15, 16, 14, 17, 15, 15, 19, 16, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 86 40 [17, 16, 16, 14, 17, 16, 18, 14, 16, 18, 17, 15, 16, 17, 20, 16, 15, 17, 15, 16, 16, 16, 15, 18, 16, 14, 17, 15, 16, 15, 16, 14, 16, 16, 17, 14, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 87
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 86 80 [16, 15, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 87
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 87 0 [19, 15, 15, 17, 16, 16, 17, 16, 15, 16, 16, 15, 16, 15, 15, 15, 16, 18, 15, 17, 16, 16, 15, 16, 18, 14, 14, 16, 16, 17, 16, 15, 15, 16, 15, 13, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 87 40 [17, 16, 17, 16, 18, 15, 14, 16, 16, 16, 17, 16, 16, 17, 13, 18, 14, 15, 14, 15, 17, 15, 16, 18, 14, 18, 16, 19, 15, 15, 15, 18, 17, 15, 15, 18, 15, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 88
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 87 80 [20, 15, 17, 15, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 88
    intro y hy hN
    by_cases h0 : y < 16
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 88 0 [15, 17, 15, 16, 17, 18, 15, 16, 15, 14, 16, 15, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h16 : y < 17
    · obtain rfl : y = 16 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h17 : y < 57
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 88 17 [15, 14, 17, 15, 20, 17, 17, 15, 17, 17, 16, 17, 16, 17, 15, 15, 17, 13, 16, 16, 14, 18, 17, 16, 16, 14, 15, 19, 15, 15, 16, 16, 15, 15, 17, 16, 14, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h57 : y < 89
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 88 57 [14, 18, 16, 15, 14, 16, 16, 16, 18, 16, 17, 16, 19, 15, 18, 16, 15, 16, 16, 16, 15, 16, 14, 15, 17, 16, 17, 15, 14, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 89
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 89 0 [17, 19, 16, 16, 15, 14, 17, 14, 15, 15, 16, 15, 17, 15, 16, 16, 16, 16, 18, 17, 15, 16, 15, 14, 17, 16, 17, 16, 17, 14, 16, 17, 16, 16, 14, 15, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 89 40 [16, 15, 15, 19, 16, 16, 17, 19, 14, 18, 15, 15, 15, 15, 14, 17, 14, 15, 16, 17, 15, 16, 16, 16, 15, 14, 19, 16, 16, 15, 16, 16, 16, 20, 14, 14, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 90
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 89 80 [16, 16, 18, 16, 15, 16, 16, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 90
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 90 0 [17, 17, 14, 15, 17, 16, 16, 14, 17, 15, 15, 17, 16, 14, 17, 15, 19, 19, 16, 15, 15, 14, 18, 15, 15, 15, 16, 17, 17, 16, 15, 16, 17, 16, 16, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 90 40 [16, 15, 17, 16, 16, 18, 18, 15, 19, 18, 20, 17, 17, 14, 15, 15, 15, 16, 16, 14, 18, 18, 17, 14, 15, 16, 15, 15, 14, 15, 16, 14, 16, 15, 14, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 91
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 90 80 [16, 15, 13, 15, 16, 16, 14, 15, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 91
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 91 0 [21, 15, 15, 16, 15, 17, 18, 16, 16, 14, 15, 16, 17, 19, 14, 16, 17, 15, 15, 14, 14, 15, 16, 15, 14, 17, 15, 15, 17, 14, 15, 14, 15, 15, 17, 16, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 91 40 [16, 16, 16, 15, 14, 17, 17, 15, 17, 17, 16, 16, 15, 17, 16, 16, 15, 16, 15, 17, 15, 18, 15, 17, 16, 18, 15, 16, 17, 15, 15, 17, 16, 14, 19, 15, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 92
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 91 80 [15, 14, 17, 15, 16, 17, 17, 19, 15, 16, 14, 25] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 92
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 92 0 [15, 15, 16, 17, 16, 17, 16, 16, 17, 15, 15, 18, 15, 15, 15, 15, 16, 15, 15, 14, 13, 15, 15, 17, 16, 16, 16, 16, 15, 15, 15, 14, 18, 15, 17, 15, 17, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 92 40 [16, 15, 15, 16, 16, 17, 18, 17, 16, 16, 15, 16, 15, 15, 17, 16, 16, 16, 16, 16, 18, 18, 18, 17, 16, 16, 17, 16, 17, 16, 14, 17, 17, 16, 16, 17, 17, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 93
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 92 80 [14, 14, 15, 16, 16, 17, 17, 14, 16, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 93
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 93 0 [19, 18, 18, 15, 15, 16, 15, 15, 17, 15, 15, 20, 16, 15, 16, 16, 19, 16, 17, 17, 17, 14, 16, 15, 16, 16, 15, 15, 16, 16, 16, 14, 17, 15, 17, 15, 15, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 93 40 [16, 15, 17, 16, 18, 17, 16, 15, 17, 16, 18, 16, 14, 15, 17, 15, 17, 16, 14, 16, 16, 16, 17, 15, 16, 17, 15, 16, 15, 15, 16, 16, 16, 16, 15, 16, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 94
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 93 80 [15, 15, 16, 20, 16, 16, 15, 18, 16, 16, 16, 18, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 94
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 94 0 [17, 16, 14, 16, 18, 15, 16, 17, 14, 15, 16, 14, 17, 15, 16, 15, 15, 16, 19, 16, 16, 15, 15, 17, 17, 16, 16, 16, 16, 18, 16, 19, 16, 18, 15, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 94 40 [16, 16, 15, 16, 16, 16, 19, 14, 14, 16, 16, 18, 15, 15, 15, 16, 16, 15, 16, 15, 16, 16, 14, 14, 14, 14, 14, 16, 13, 16, 15, 15, 18, 17, 13, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 95
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 94 80 [14, 16, 18, 18, 15, 15, 16, 17, 19, 18, 15, 16, 18, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 95
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 95 0 [16, 15, 14, 15, 17, 18, 15, 18, 16, 15, 18, 16, 15, 16, 17, 18, 15, 17, 16, 14, 17, 17, 16, 17, 16, 15, 15, 15, 15, 15, 17, 17, 14, 16, 15, 16, 16, 17, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 95 40 [17, 15, 15, 15, 16, 15, 16, 15, 17, 15, 16, 16, 16, 15, 15, 15, 16, 15, 16, 15, 20, 16, 14, 18, 15, 14, 15, 18, 16, 15, 17, 15, 16, 16, 15, 15, 14, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 96
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 95 80 [16, 15, 18, 16, 15, 15, 17, 18, 19, 15, 15, 19, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 96
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 96 0 [17, 17, 16, 15, 21, 15, 18, 15, 14, 16, 17, 15, 16, 16, 15, 15, 15, 15, 15, 18, 14, 16, 16, 16, 17, 16, 16, 19, 15, 17, 14, 14, 16, 15, 15, 13, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 42
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 96 40 [16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h42 : y < 43
    · obtain rfl : y = 42 := by omega
      exact good_of_flags (n := 15) gsOK [(763, 865, -7, -2)]
        (by decide +kernel) (by decide +kernel)
    by_cases h43 : y < 83
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 96 43 [14, 15, 16, 14, 15, 16, 17, 15, 17, 17, 15, 14, 18, 15, 18, 16, 16, 15, 15, 17, 16, 15, 20, 14, 17, 16, 13, 16, 16, 15, 16, 15, 15, 17, 15, 16, 16, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h83 : y < 97
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 96 83 [18, 16, 16, 17, 14, 15, 15, 18, 16, 15, 16, 16, 16, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 97
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 97 0 [16, 16, 15, 15, 15, 15, 15, 16, 17, 16, 19, 15, 16, 19, 17, 17, 18, 16, 15, 14, 15, 15, 17, 16, 14, 16, 16, 15, 17, 16, 15, 14, 16, 15, 15, 13, 14, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 97 40 [16, 17, 14, 15, 15, 16, 15, 14, 16, 18, 17, 17, 18, 15, 16, 17, 18, 14, 17, 16, 16, 17, 18, 17, 17, 16, 15, 15, 17, 16, 15, 17, 19, 17, 16, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 98
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 97 80 [14, 16, 16, 16, 21, 16, 15, 15, 17, 16, 16, 14, 14, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 98
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 98 0 [15, 16, 17, 16, 14, 16, 15, 16, 15, 15, 16, 17, 14, 15, 15, 15, 16, 15, 15, 15, 16, 15, 15, 16, 14, 19, 21, 15, 15, 16, 16, 14, 15, 16, 14, 15, 17, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 98 40 [14, 15, 15, 17, 16, 18, 17, 17, 15, 15, 18, 17, 15, 16, 15, 16, 16, 17, 16, 21, 16, 14, 16, 15, 20, 16, 17, 16, 17, 15, 15, 15, 16, 14, 15, 18, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 99
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 98 80 [19, 15, 15, 16, 17, 15, 15, 16, 18, 15, 17, 16, 14, 23, 15, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 99
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 99 0 [17, 16, 15, 16, 17, 14, 18, 16, 17, 15, 20, 16, 17, 16, 16, 15, 15, 15, 16, 16, 15, 16, 16, 16, 17, 14, 17, 17, 15, 17, 16, 18, 15, 16, 15, 17, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 99 40 [17, 15, 16, 16, 15, 17, 16, 15, 15, 15, 16, 15, 16, 16, 14, 16, 16, 16, 17, 15, 14, 16, 17, 16, 16, 19, 17, 16, 14, 16, 18, 16, 16, 15, 15, 19, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 100
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 99 80 [14, 17, 17, 17, 16, 17, 14, 20, 16, 14, 17, 16, 17, 16, 16, 16, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 100
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 100 0 [21, 16, 17, 16, 16, 15, 15, 14, 15, 15, 15, 16, 15, 16, 15, 19, 18, 16, 17, 16, 16, 15, 16, 15, 15, 16, 15, 17, 16, 15, 17, 15, 15, 15, 15, 15, 16, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 100 40 [16, 15, 16, 17, 16, 17, 15, 15, 15, 15, 16, 17, 14, 15, 16, 14, 15, 16, 14, 14, 15, 17, 16, 14, 16, 17, 14, 17, 15, 15, 14, 15, 15, 15, 16, 14, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 101
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 100 80 [17, 14, 15, 16, 18, 15, 18, 15, 16, 17, 15, 16, 18, 15, 16, 18, 15, 15, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 101
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 101 0 [17, 15, 15, 14, 17, 16, 18, 15, 14, 15, 16, 14, 16, 16, 14, 16, 16, 16, 16, 16, 14, 16, 15, 17, 15, 17, 18, 16, 17, 16, 17, 15, 15, 15, 15, 17, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 101 40 [14, 15, 16, 17, 15, 16, 17, 18, 14, 15, 14, 15, 17, 15, 17, 14, 16, 15, 14, 15, 15, 16, 15, 15, 14, 16, 16, 17, 17, 16, 14, 22, 14, 18, 17, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 102
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 101 80 [17, 15, 16, 15, 15, 15, 18, 17, 16, 16, 16, 15, 15, 13, 19, 16, 18, 15, 16, 16, 20, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 102
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 102 0 [15, 17, 18, 15, 17, 17, 17, 15, 17, 16, 16, 19, 15, 15, 17, 17, 16, 14, 15, 15, 16, 16, 17, 16, 17, 15, 16, 15, 16, 15, 17, 14, 16, 17, 15, 14, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 102 40 [15, 15, 15, 14, 15, 16, 16, 16, 15, 16, 16, 17, 17, 14, 16, 16, 20, 18, 14, 15, 17, 18, 20, 14, 15, 17, 15, 16, 17, 17, 16, 15, 15, 16, 16, 15, 20, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 103
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 102 80 [15, 15, 16, 16, 16, 15, 15, 16, 18, 16, 16, 15, 14, 17, 15, 18, 15, 16, 18, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 103
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 103 0 [15, 17, 15, 16, 15, 17, 16, 16, 16, 15, 15, 16, 18, 16, 17, 17, 15, 18, 14, 14, 16, 17, 15, 15, 16, 17, 16, 14, 16, 14, 16, 15, 17, 15, 14, 16, 14, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 103 40 [16, 16, 15, 14, 17, 16, 15, 20, 16, 18, 15, 16, 16, 15, 15, 15, 15, 15, 17, 17, 16, 14, 16, 16, 17, 15, 16, 15, 16, 15, 15, 16, 16, 18, 16, 15, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 104
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 103 80 [16, 17, 18, 17, 17, 17, 14, 15, 15, 14, 17, 14, 16, 15, 15, 15, 15, 13, 19, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 104
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 104 0 [19, 14, 17, 15, 16, 15, 19, 16, 16, 15, 15, 14, 16, 16, 15, 15, 16, 15, 15, 14, 14, 17, 15, 16, 15, 16, 16, 15, 18, 15, 14, 16, 16, 16, 17, 15, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 104 40 [18, 14, 14, 18, 16, 17, 18, 20, 15, 16, 17, 16, 14, 16, 15, 16, 14, 14, 16, 15, 15, 17, 15, 15, 15, 16, 16, 17, 16, 17, 14, 16, 17, 15, 15, 15, 18, 16, 18, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 105
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 104 80 [17, 16, 17, 15, 16, 17, 16, 15, 14, 17, 18, 14, 15, 16, 16, 16, 17, 16, 17, 16, 15, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 105
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 105 0 [17, 15, 14, 15, 15, 16, 16, 16, 16, 17, 15, 17, 15, 18, 15, 17, 15, 17, 18, 17, 16, 17, 17, 15, 18, 17, 15, 16, 15, 18, 15, 17, 16, 15, 18, 16, 18, 18, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 105 40 [15, 15, 17, 18, 16, 16, 17, 15, 17, 14, 14, 15, 15, 15, 15, 17, 16, 15, 14, 16, 15, 15, 18, 16, 15, 16, 16, 14, 18, 14, 15, 16, 14, 14, 16, 17, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 106
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 105 80 [16, 14, 17, 15, 14, 14, 15, 16, 17, 15, 16, 19, 15, 15, 16, 16, 17, 17, 16, 15, 17, 15, 13, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 106
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 106 0 [12, 14, 15, 14, 14, 14, 16, 17, 14, 14, 15, 14, 17, 16, 16, 17, 16, 15, 18, 15, 14, 16, 15, 16, 15, 16, 16, 16, 17, 16, 18, 15, 17, 18, 15, 18, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 106 40 [16, 17, 14, 16, 13, 16, 15, 22, 15, 14, 17, 18, 15, 16, 15, 16, 16, 16, 14, 15, 15, 14, 16, 17, 16, 16, 15, 14, 15, 15, 15, 17, 15, 15, 16, 17, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 107
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 106 80 [16, 18, 18, 15, 14, 17, 16, 15, 16, 18, 15, 16, 15, 19, 15, 18, 16, 16, 14, 18, 15, 15, 16, 16, 16, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 107
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 107 0 [16, 17, 16, 15, 16, 17, 15, 15, 15, 15, 15, 15, 15, 17, 15, 15, 16, 16, 16, 14, 16, 15, 17, 16, 16, 16, 15, 17, 16, 14, 15, 16, 17, 14, 16, 15, 19, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 107 40 [17, 15, 16, 16, 14, 15, 16, 16, 16, 15, 15, 16, 15, 17, 15, 16, 16, 17, 16, 18, 14, 16, 17, 13, 19, 16, 14, 16, 16, 15, 15, 15, 16, 15, 15, 18, 15, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 108
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 107 80 [16, 15, 16, 15, 14, 17, 15, 18, 16, 17, 16, 15, 15, 17, 18, 16, 17, 16, 14, 15, 15, 16, 16, 14, 15, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 108
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 108 0 [18, 15, 17, 17, 16, 15, 14, 16, 16, 15, 16, 19, 15, 13, 16, 16, 15, 16, 16, 15, 16, 16, 19, 17, 15, 14, 14, 15, 15, 15, 14, 14, 16, 14, 15, 16, 15, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 108 40 [14, 15, 16, 16, 16, 18, 15, 16, 15, 14, 16, 15, 16, 15, 17, 19, 15, 17, 15, 16, 16, 16, 17, 15, 15, 19, 17, 15, 16, 19, 16, 19, 16, 15, 13, 16, 16, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 109
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 108 80 [16, 18, 15, 14, 17, 14, 16, 17, 15, 15, 15, 15, 16, 16, 14, 15, 15, 14, 15, 16, 17, 17, 16, 16, 15, 16, 17, 18, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 109
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 109 0 [18, 15, 16, 16, 14, 13, 15, 15, 17, 15, 16, 15, 17, 15, 14, 16, 14, 17, 14, 19, 15, 17, 17, 16, 15, 15, 15, 15, 16, 17, 15, 15, 17, 16, 16, 17, 18, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 109 40 [15, 15, 17, 16, 17, 16, 15, 13, 16, 15, 15, 16, 18, 16, 16, 15, 15, 15, 15, 15, 15, 17, 16, 16, 16, 15, 16, 15, 16, 16, 16, 17, 18, 16, 16, 14, 17, 15, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 110
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 109 80 [15, 15, 15, 15, 15, 17, 16, 16, 15, 14, 15, 15, 18, 16, 13, 16, 17, 18, 15, 16, 14, 15, 15, 15, 15, 16, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 110
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 110 0 [14, 15, 14, 15, 15, 15, 14, 16, 17, 16, 16, 17, 15, 17, 15, 16, 13, 14, 17, 19, 16, 15, 16, 16, 16, 15, 14, 15, 15, 16, 16, 15, 14, 17, 15, 15, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 74
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 110 40 [16, 17, 16, 17, 19, 14, 19, 16, 19, 15, 17, 17, 15, 16, 18, 15, 19, 15, 14, 14, 15, 14, 15, 17, 18, 16, 17, 15, 17, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h74 : y < 75
    · obtain rfl : y = 74 := by omega
      exact good_of_flags (n := 17) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h75 : y < 111
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 110 75 [17, 15, 15, 17, 15, 18, 17, 15, 15, 17, 15, 17, 14, 16, 17, 14, 16, 18, 15, 17, 15, 15, 14, 16, 16, 15, 16, 15, 16, 16, 15, 17, 19, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 111
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 111 0 [16, 17, 14, 16, 17, 15, 15, 15, 16, 15, 16, 18, 15, 15, 14, 15, 20, 15, 17, 15, 16, 15, 16, 16, 16, 14, 15, 14, 15, 18, 16, 14, 18, 15, 16, 18, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 111 40 [17, 16, 16, 15, 14, 15, 16, 17, 15, 18, 15, 16, 16, 14, 17, 16, 19, 18, 18, 17, 15, 15, 14, 15, 14, 15, 15, 15, 15, 16, 17, 17, 16, 16, 15, 16, 15, 15, 13, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 112
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 111 80 [15, 15, 15, 18, 15, 17, 15, 16, 15, 15, 16, 16, 16, 15, 16, 16, 15, 14, 15, 15, 16, 15, 17, 16, 14, 17, 17, 16, 17, 14, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 112
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 112 0 [17, 19, 16, 16, 16, 15, 17, 16, 14, 19, 16, 14, 16, 15, 16, 16, 16, 15, 15, 16, 19, 15, 15, 13, 16, 17, 15, 15, 15, 14, 14, 16, 16, 15, 16, 17, 15, 22, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 112 40 [16, 16, 16, 17, 15, 15, 17, 15, 15, 18, 16, 15, 18, 16, 16, 15, 15, 15, 16, 15, 14, 16, 18, 15, 17, 14, 16, 16, 14, 15, 18, 16, 17, 16, 17, 14, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 113
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 112 80 [15, 16, 16, 20, 15, 16, 15, 15, 16, 15, 15, 16, 16, 15, 14, 16, 16, 15, 17, 15, 18, 16, 17, 15, 15, 18, 14, 15, 15, 16, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 113
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 113 0 [17, 16, 16, 16, 16, 17, 15, 18, 15, 14, 19, 15, 16, 16, 16, 16, 15, 16, 15, 14, 17, 15, 16, 18, 18, 16, 14, 14, 14, 16, 17, 15, 15, 14, 14, 16, 15, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 113 40 [16, 17, 14, 15, 17, 14, 16, 15, 18, 15, 15, 18, 16, 16, 15, 16, 15, 14, 16, 18, 19, 17, 15, 19, 16, 15, 18, 19, 15, 16, 17, 17, 15, 15, 18, 18, 19, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 114
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 113 80 [16, 16, 18, 15, 17, 14, 17, 16, 15, 15, 17, 16, 17, 16, 17, 16, 16, 16, 16, 15, 14, 15, 16, 15, 14, 16, 17, 16, 17, 16, 15, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 114
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 114 0 [15, 15, 15, 15, 16, 16, 15, 15, 15, 16, 15, 17, 16, 16, 16, 15, 18, 16, 17, 15, 14, 16, 16, 17, 15, 15, 17, 15, 14, 14, 18, 16, 18, 16, 19, 15, 15, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 114 40 [17, 15, 16, 16, 18, 15, 16, 14, 18, 18, 15, 14, 15, 18, 14, 19, 14, 18, 16, 17, 20, 16, 15, 16, 21, 19, 17, 16, 16, 16, 18, 14, 14, 15, 16, 17, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 115
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 114 80 [17, 15, 17, 16, 15, 16, 15, 15, 14, 15, 16, 16, 17, 15, 15, 14, 15, 15, 14, 17, 15, 18, 15, 16, 15, 17, 18, 14, 14, 17, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 115
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 115 0 [14, 17, 15, 17, 17, 14, 15, 18, 14, 15, 15, 16, 15, 17, 18, 16, 15, 16, 18, 15, 15, 15, 18, 14, 16, 15, 15, 16, 16, 14, 17, 16, 15, 17, 17, 14, 21, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 115 40 [15, 16, 15, 17, 15, 15, 18, 15, 18, 16, 15, 14, 16, 16, 15, 16, 16, 17, 16, 17, 15, 13, 15, 15, 21, 16, 15, 14, 18, 15, 15, 14, 16, 15, 17, 16, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 116
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 115 80 [17, 15, 14, 15, 14, 15, 17, 15, 15, 16, 16, 15, 17, 15, 18, 15, 16, 17, 17, 15, 15, 15, 16, 17, 15, 15, 18, 16, 18, 15, 15, 15, 15, 17, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 116
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 116 0 [15, 16, 15, 17, 16, 16, 16, 15, 17, 15, 16, 15, 17, 17, 16, 17, 16, 19, 16, 15, 16, 17, 16, 17, 15, 15, 18, 17, 17, 15, 19, 16, 15, 15, 15, 15, 18, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 116 40 [14, 15, 16, 17, 16, 15, 16, 16, 17, 14, 16, 16, 16, 16, 19, 15, 15, 14, 18, 15, 14, 14, 14, 16, 17, 19, 17, 17, 16, 17, 17, 15, 17, 15, 16, 16, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 117
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 116 80 [15, 16, 13, 20, 17, 15, 17, 16, 15, 16, 17, 18, 16, 14, 16, 20, 16, 17, 15, 16, 15, 14, 19, 15, 15, 14, 15, 16, 18, 17, 16, 15, 16, 17, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 117
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 117 0 [15, 15, 15, 17, 18, 16, 15, 17, 16, 18, 15, 15, 17, 14, 14, 16, 16, 15, 14, 16, 16, 16, 15, 16, 17, 16, 16, 15, 15, 16, 14, 17, 15, 15, 20, 15, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 44
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 117 40 [16, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h44 : y < 45
    · obtain rfl : y = 44 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h45 : y < 85
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 117 45 [14, 17, 15, 14, 16, 14, 14, 16, 15, 15, 16, 14, 15, 16, 14, 13, 14, 15, 14, 15, 16, 16, 15, 15, 16, 16, 16, 15, 16, 15, 16, 15, 15, 17, 16, 16, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h85 : y < 118
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 117 85 [17, 15, 19, 16, 15, 19, 15, 17, 16, 17, 18, 16, 16, 15, 18, 15, 17, 17, 16, 17, 16, 17, 16, 13, 14, 17, 16, 14, 15, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 118
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 118 0 [14, 15, 15, 14, 21, 16, 17, 16, 17, 15, 15, 16, 15, 16, 16, 18, 18, 15, 14, 18, 19, 20, 16, 14, 15, 18, 16, 15, 14, 18, 16, 16, 17, 15, 14, 18, 14, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 118 40 [16, 16, 17, 15, 18, 14, 14, 16, 15, 16, 15, 15, 16, 15, 16, 16, 15, 17, 15, 15, 16, 16, 16, 17, 19, 17, 15, 15, 15, 16, 15, 16, 17, 14, 15, 18, 16, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 119
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 118 80 [16, 16, 15, 15, 18, 15, 15, 17, 14, 15, 15, 15, 17, 18, 14, 17, 18, 16, 14, 15, 15, 16, 18, 16, 14, 18, 16, 15, 18, 16, 15, 16, 14, 14, 16, 15, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 119
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 119 0 [17, 19, 18, 16, 16, 16, 14, 16, 18, 15, 17, 14, 17, 16, 15, 19, 14, 16, 15, 17, 16, 15, 15, 15, 16, 14, 15, 17, 16, 15, 15, 16, 17, 16, 15, 15, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 119 40 [15, 16, 16, 15, 16, 16, 15, 15, 15, 17, 15, 16, 15, 15, 19, 15, 16, 16, 16, 16, 15, 16, 16, 18, 16, 14, 16, 15, 16, 16, 15, 16, 14, 15, 16, 15, 18, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 119 80 [15, 15, 15, 13, 14, 16, 18, 15, 15, 14, 17, 16, 16, 19, 14, 15, 14, 17, 15, 18, 19, 15, 17, 16, 15, 13, 14, 18, 16, 17, 15, 16, 15, 16, 16, 17, 15, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 120
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 120 0 [15, 16, 16, 16, 17, 14, 17, 17, 17, 15, 18, 16, 14, 15, 15, 19, 15, 15, 16, 15, 14, 15, 15, 15, 16, 16, 16, 15, 15, 15, 15, 16, 14, 16, 16, 16, 16, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 120 40 [16, 15, 16, 15, 16, 17, 15, 15, 15, 15, 16, 15, 17, 18, 15, 17, 15, 16, 16, 15, 16, 17, 18, 16, 16, 16, 15, 17, 17, 15, 16, 14, 16, 14, 15, 15, 14, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 120 80 [17, 15, 16, 17, 14, 17, 19, 15, 15, 15, 14, 15, 16, 14, 16, 17, 16, 16, 16, 15, 15, 17, 15, 18, 16, 15, 19, 15, 19, 16, 13, 15, 16, 17, 15, 16, 15, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 121
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 120 120 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 121
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 121 0 [15, 19, 17, 15, 15, 16, 15, 15, 15, 15, 20, 19, 16, 15, 17, 15, 14, 15, 14, 17, 16, 15, 15, 16, 15, 16, 14, 16, 16, 16, 15, 15, 16, 14, 17, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 121 40 [15, 18, 17, 17, 17, 15, 15, 17, 15, 15, 15, 16, 17, 15, 15, 16, 15, 15, 15, 19, 15, 15, 14, 16, 17, 15, 16, 16, 16, 15, 16, 15, 14, 19, 15, 16, 14, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 121 80 [16, 17, 15, 15, 15, 15, 18, 15, 16, 15, 18, 15, 15, 15, 15, 17, 16, 17, 17, 14, 16, 17, 16, 16, 15, 15, 14, 14, 16, 16, 16, 14, 16, 17, 17, 15, 18, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 122
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 121 120 [17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
