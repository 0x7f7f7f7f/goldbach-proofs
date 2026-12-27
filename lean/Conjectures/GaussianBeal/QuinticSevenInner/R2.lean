import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL2 : List Nat := [122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150]

set_option maxHeartbeats 0 in
theorem rowsOK2 : ∀ t ∈ rowsL2, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 122
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 122 0 [16, 16, 15, 15, 14, 15, 15, 15, 14, 16, 18, 15, 15, 18, 16, 17, 18, 14, 17, 15, 15, 19, 15, 16, 14, 17, 14, 19, 16, 16, 17, 20, 16, 15, 17, 16, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 122 40 [17, 16, 14, 15, 16, 14, 17, 15, 16, 15, 17, 14, 16, 16, 15, 17, 15, 16, 16, 16, 17, 17, 16, 17, 15, 15, 16, 14, 14, 18, 17, 15, 17, 16, 16, 16, 16, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 122 80 [16, 14, 17, 14, 17, 16, 17, 16, 14, 15, 16, 18, 15, 15, 17, 14, 17, 16, 15, 19, 15, 17, 15, 14, 16, 14, 13, 16, 17, 15, 16, 15, 15, 16, 14, 13, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 123
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 122 120 [17, 16, 27] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 123
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 123 0 [14, 15, 16, 18, 16, 20, 15, 16, 17, 14, 17, 16, 15, 15, 19, 14, 15, 15, 15, 14, 17, 15, 16, 19, 16, 16, 15, 16, 16, 16, 17, 15, 16, 18, 16, 18, 18, 15, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 123 40 [15, 17, 17, 16, 16, 16, 15, 15, 15, 16, 17, 15, 18, 15, 16, 17, 15, 17, 16, 17, 15, 16, 15, 16, 15, 16, 18, 15, 18, 14, 16, 15, 15, 15, 14, 15, 16, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 123 80 [15, 17, 16, 15, 16, 15, 17, 14, 19, 19, 17, 18, 14, 17, 16, 14, 15, 17, 15, 16, 15, 16, 16, 16, 16, 15, 16, 15, 16, 14, 16, 17, 18, 15, 17, 15, 15, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 124
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 123 120 [18, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 124
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 124 0 [15, 20, 15, 17, 17, 16, 15, 16, 17, 17, 15, 20, 16, 15, 18, 16, 15, 15, 15, 17, 17, 18, 16, 15, 15, 15, 16, 16, 14, 14, 16, 16, 15, 15, 14, 15, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 124 40 [16, 18, 14, 17, 19, 16, 16, 17, 17, 16, 17, 14, 18, 17, 15, 17, 14, 16, 17, 15, 16, 15, 18, 15, 19, 19, 15, 18, 19, 17, 16, 15, 15, 15, 15, 14, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 124 80 [15, 15, 17, 16, 15, 15, 15, 17, 16, 14, 15, 17, 15, 14, 15, 15, 16, 17, 16, 15, 14, 15, 15, 15, 15, 14, 15, 14, 16, 15, 15, 16, 16, 15, 16, 18, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 125
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 124 120 [15, 16, 14, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 125
    intro y hy hN
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 18) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 41
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 125 1 [16, 15, 17, 17, 17, 15, 16, 18, 15, 19, 17, 15, 17, 18, 16, 16, 14, 15, 17, 18, 16, 18, 18, 16, 18, 14, 16, 20, 14, 15, 21, 19, 17, 14, 16, 15, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h41 : y < 81
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 125 41 [17, 17, 15, 14, 13, 16, 15, 15, 15, 15, 15, 13, 17, 16, 15, 17, 16, 18, 16, 17, 15, 14, 15, 17, 15, 17, 15, 15, 15, 16, 18, 15, 16, 16, 18, 17, 18, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 121
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 125 81 [16, 17, 17, 14, 16, 18, 14, 15, 15, 16, 15, 20, 14, 15, 14, 14, 15, 16, 17, 17, 16, 16, 18, 15, 14, 14, 16, 16, 16, 16, 15, 18, 15, 16, 16, 15, 17, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 125
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 125 121 [15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h125 : y < 126
    · obtain rfl : y = 125 := by omega
      exact good_of_flags (n := 16) gsOK [(476, 2226, 0, 7)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · -- row 126
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 126 0 [17, 15, 16, 16, 15, 16, 15, 15, 15, 15, 14, 20, 16, 17, 16, 16, 15, 15, 15, 17, 15, 17, 16, 16, 15, 16, 17, 14, 20, 17, 15, 16, 14, 15, 15, 17, 15, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 126 40 [15, 16, 17, 14, 17, 15, 16, 15, 17, 16, 15, 14, 14, 16, 16, 15, 17, 16, 18, 15, 16, 14, 15, 16, 16, 16, 15, 16, 14, 17, 15, 18, 15, 16, 15, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 126 80 [15, 15, 18, 15, 16, 15, 14, 16, 17, 15, 16, 16, 16, 17, 16, 16, 17, 16, 16, 18, 17, 16, 16, 15, 16, 15, 16, 16, 17, 16, 15, 18, 16, 17, 18, 15, 15, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 127
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 126 120 [16, 16, 20, 17, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 127
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 127 0 [17, 16, 15, 15, 16, 16, 16, 15, 16, 17, 16, 15, 17, 15, 14, 17, 17, 17, 15, 16, 16, 17, 16, 16, 17, 16, 17, 16, 16, 15, 18, 16, 14, 15, 18, 14, 16, 17, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 127 40 [15, 16, 16, 15, 15, 15, 16, 13, 13, 16, 18, 14, 15, 16, 16, 16, 18, 15, 17, 16, 15, 18, 16, 15, 17, 17, 16, 15, 17, 15, 17, 13, 14, 16, 15, 17, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 127 80 [17, 14, 15, 14, 16, 17, 19, 15, 16, 15, 17, 17, 16, 19, 15, 16, 16, 18, 15, 16, 13, 17, 15, 17, 18, 15, 15, 16, 17, 14, 18, 14, 17, 17, 18, 17, 16, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 128
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 127 120 [14, 13, 13, 14, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 128
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 128 0 [14, 14, 16, 17, 17, 16, 15, 15, 17, 14, 16, 14, 16, 16, 17, 15, 15, 15, 17, 14, 16, 15, 15, 15, 15, 17, 16, 16, 21, 17, 17, 15, 14, 17, 19, 19, 16, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 128 40 [15, 15, 15, 16, 15, 15, 16, 16, 15, 15, 14, 17, 20, 16, 15, 16, 15, 15, 15, 15, 16, 15, 15, 16, 16, 14, 16, 16, 14, 17, 17, 17, 13, 15, 17, 15, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 128 80 [16, 19, 15, 14, 17, 16, 16, 18, 15, 15, 14, 17, 15, 15, 17, 15, 17, 16, 15, 16, 15, 14, 16, 16, 17, 15, 18, 15, 16, 16, 17, 14, 16, 15, 18, 16, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 128
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 128 120 [16, 16, 16, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 129
    · obtain rfl : y = 128 := by omega
      exact good_of_flags (n := 21) gsOK [(1351, 1351, 0, 0), (327, 2375, 0, 8)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · -- row 129
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 129 0 [19, 15, 17, 15, 17, 16, 16, 15, 16, 16, 16, 14, 17, 16, 17, 16, 16, 17, 15, 15, 16, 16, 16, 16, 15, 15, 17, 17, 16, 14, 16, 16, 14, 16, 16, 15, 15, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 129 40 [15, 16, 16, 15, 14, 16, 15, 16, 18, 14, 15, 15, 16, 15, 16, 15, 16, 14, 15, 19, 16, 16, 16, 17, 17, 15, 19, 15, 15, 18, 17, 15, 15, 16, 17, 16, 16, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 129 80 [16, 16, 15, 16, 14, 16, 16, 15, 16, 14, 15, 16, 16, 15, 15, 15, 18, 17, 15, 15, 16, 15, 16, 14, 16, 15, 15, 15, 16, 17, 15, 14, 19, 19, 14, 16, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 130
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 129 120 [15, 16, 13, 17, 17, 17, 16, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 130
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 130 0 [19, 17, 17, 16, 17, 16, 17, 15, 17, 18, 15, 15, 19, 16, 15, 14, 15, 16, 17, 15, 17, 14, 14, 17, 16, 16, 16, 15, 14, 17, 16, 20, 16, 16, 16, 17, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 130 40 [16, 14, 16, 15, 18, 16, 18, 17, 18, 15, 15, 13, 17, 15, 15, 17, 15, 17, 16, 16, 15, 15, 19, 18, 19, 16, 18, 16, 15, 17, 15, 18, 17, 17, 18, 16, 15, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 130 80 [15, 15, 17, 16, 16, 14, 16, 17, 13, 16, 14, 17, 18, 18, 17, 17, 17, 16, 17, 15, 15, 18, 16, 17, 15, 14, 15, 17, 15, 17, 16, 15, 16, 16, 13, 16, 17, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 131
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 130 120 [16, 14, 15, 16, 16, 14, 17, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 131
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 131 0 [18, 15, 19, 16, 15, 18, 16, 15, 16, 17, 14, 14, 14, 16, 17, 15, 16, 16, 16, 15, 16, 16, 16, 15, 17, 16, 15, 17, 15, 17, 14, 14, 15, 16, 15, 16, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 131 40 [15, 14, 16, 14, 15, 16, 16, 16, 17, 14, 14, 18, 17, 17, 14, 15, 18, 16, 15, 17, 14, 17, 14, 18, 16, 14, 15, 16, 22, 19, 16, 15, 17, 14, 16, 16, 17, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 131 80 [14, 17, 17, 15, 17, 17, 16, 16, 18, 17, 15, 14, 15, 15, 14, 15, 16, 16, 16, 16, 14, 14, 15, 14, 16, 16, 14, 16, 16, 16, 16, 15, 15, 16, 16, 17, 14, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 132
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 131 120 [15, 16, 18, 16, 20, 18, 15, 17, 17, 15, 18, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 132
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 132 0 [16, 15, 16, 15, 15, 13, 16, 15, 15, 17, 18, 15, 16, 15, 15, 17, 16, 16, 18, 17, 16, 15, 16, 15, 16, 17, 16, 18, 19, 14, 17, 17, 16, 17, 16, 17, 15, 19, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 132 40 [18, 16, 16, 15, 17, 14, 15, 16, 16, 15, 17, 17, 15, 15, 16, 15, 15, 17, 18, 16, 16, 17, 15, 16, 16, 15, 17, 19, 14, 17, 16, 15, 17, 15, 17, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 132 80 [16, 17, 16, 14, 17, 15, 15, 16, 17, 15, 16, 16, 16, 15, 14, 16, 18, 16, 15, 15, 15, 19, 15, 15, 16, 16, 15, 15, 17, 17, 16, 16, 14, 16, 17, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 133
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 132 120 [16, 14, 15, 15, 16, 17, 15, 14, 16, 15, 15, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 133
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 133 0 [19, 16, 17, 15, 15, 14, 14, 16, 16, 14, 16, 15, 16, 17, 17, 15, 16, 17, 17, 15, 15, 15, 15, 17, 16, 16, 17, 15, 16, 17, 17, 16, 16, 16, 16, 16, 18, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 133 40 [19, 15, 16, 14, 15, 16, 18, 17, 16, 16, 15, 16, 17, 17, 14, 14, 15, 14, 16, 15, 15, 15, 15, 15, 16, 17, 18, 16, 14, 15, 15, 16, 15, 16, 15, 16, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 133 80 [17, 15, 16, 16, 17, 16, 16, 15, 16, 15, 16, 16, 16, 16, 16, 15, 14, 17, 16, 14, 16, 16, 15, 16, 15, 14, 16, 19, 16, 17, 19, 14, 17, 15, 16, 14, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 134
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 133 120 [14, 15, 15, 17, 17, 14, 17, 15, 14, 15, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 134
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 134 0 [19, 17, 17, 15, 16, 17, 15, 15, 17, 16, 18, 16, 14, 16, 17, 15, 14, 14, 17, 16, 16, 15, 16, 16, 16, 15, 14, 15, 17, 15, 15, 15, 15, 16, 15, 17, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 134 40 [18, 16, 18, 16, 13, 18, 16, 13, 16, 16, 17, 16, 14, 15, 17, 17, 19, 15, 15, 15, 16, 16, 16, 16, 17, 17, 15, 15, 20, 17, 15, 14, 15, 16, 15, 14, 17, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 134 80 [15, 15, 16, 15, 15, 19, 15, 17, 15, 16, 17, 16, 15, 17, 16, 15, 14, 16, 16, 15, 16, 16, 15, 17, 16, 14, 15, 18, 17, 15, 16, 16, 15, 16, 16, 16, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 135
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 134 120 [14, 17, 18, 14, 15, 15, 16, 16, 14, 16, 17, 15, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 135
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 135 0 [19, 15, 16, 16, 15, 14, 18, 17, 16, 15, 15, 14, 19, 14, 15, 16, 18, 17, 15, 16, 16, 15, 17, 15, 16, 15, 16, 15, 13, 15, 18, 18, 15, 15, 15, 17, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 135 40 [15, 16, 16, 17, 16, 15, 15, 14, 15, 18, 15, 16, 14, 16, 16, 18, 15, 17, 15, 16, 16, 16, 15, 18, 14, 16, 14, 14, 15, 16, 17, 16, 16, 16, 15, 17, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 135 80 [15, 14, 14, 15, 18, 15, 15, 15, 15, 15, 15, 16, 17, 15, 15, 16, 16, 17, 15, 16, 16, 17, 14, 15, 16, 16, 17, 15, 13, 16, 17, 15, 15, 17, 15, 16, 16, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 136
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 135 120 [15, 17, 17, 14, 15, 16, 15, 15, 15, 16, 16, 14, 17, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 136
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 136 0 [19, 17, 17, 16, 18, 15, 15, 16, 16, 18, 16, 15, 17, 15, 17, 16, 16, 14, 16, 16, 15, 16, 13, 16, 15, 14, 16, 18, 16, 15, 16, 16, 16, 14, 14, 15, 15, 14, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 136 40 [15, 15, 14, 15, 16, 16, 15, 18, 14, 14, 15, 16, 14, 16, 16, 17, 15, 17, 14, 15, 15, 16, 17, 16, 19, 14, 17, 17, 17, 17, 15, 15, 16, 16, 16, 17, 14, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 136 80 [15, 17, 15, 14, 15, 17, 15, 15, 14, 16, 16, 17, 15, 16, 15, 17, 17, 14, 16, 17, 13, 15, 15, 15, 15, 15, 16, 15, 16, 14, 16, 16, 15, 15, 17, 18, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 137
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 136 120 [15, 17, 17, 16, 17, 16, 16, 15, 16, 16, 15, 17, 17, 16, 16, 16, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 137
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 137 0 [21, 16, 13, 16, 15, 17, 16, 17, 17, 16, 17, 14, 16, 16, 15, 18, 15, 17, 16, 16, 16, 15, 15, 15, 15, 15, 14, 16, 16, 17, 16, 18, 15, 17, 19, 15, 15, 19, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 137 40 [19, 16, 15, 16, 16, 15, 17, 15, 15, 16, 15, 16, 16, 14, 18, 17, 16, 16, 16, 15, 14, 17, 17, 16, 16, 16, 15, 19, 16, 17, 18, 15, 15, 15, 15, 16, 17, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 137 80 [17, 17, 16, 18, 18, 15, 18, 15, 16, 19, 15, 16, 15, 15, 15, 15, 20, 15, 15, 17, 15, 15, 17, 15, 16, 15, 14, 17, 16, 15, 16, 14, 16, 15, 17, 15, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 138
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 137 120 [16, 15, 19, 16, 14, 16, 17, 15, 17, 16, 14, 16, 16, 18, 18, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 138
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 138 0 [13, 15, 17, 14, 16, 15, 15, 16, 15, 15, 15, 16, 15, 15, 17, 14, 15, 15, 18, 16, 18, 15, 16, 16, 17, 18, 15, 15, 17, 17, 15, 15, 15, 15, 16, 15, 15, 18, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 138 40 [15, 16, 15, 16, 15, 16, 15, 14, 14, 17, 16, 15, 17, 16, 15, 15, 16, 15, 18, 14, 13, 16, 14, 15, 15, 17, 16, 15, 16, 16, 14, 16, 16, 16, 15, 15, 17, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 138 80 [15, 14, 17, 17, 16, 15, 16, 16, 15, 16, 15, 15, 16, 17, 15, 19, 15, 17, 16, 16, 15, 17, 16, 17, 17, 15, 17, 14, 15, 14, 18, 15, 14, 15, 15, 16, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 139
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 138 120 [16, 15, 14, 15, 16, 15, 16, 15, 17, 16, 16, 15, 15, 17, 14, 14, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 139
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 139 0 [15, 16, 17, 16, 15, 15, 14, 15, 16, 14, 18, 17, 18, 16, 16, 15, 15, 18, 18, 16, 15, 16, 16, 15, 16, 16, 17, 17, 16, 17, 15, 15, 19, 15, 19, 18, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 139 40 [17, 14, 18, 16, 16, 16, 15, 16, 15, 14, 15, 15, 15, 14, 16, 17, 16, 19, 16, 16, 18, 14, 15, 15, 13, 15, 16, 16, 15, 17, 15, 15, 15, 16, 17, 15, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 139 80 [16, 15, 16, 15, 15, 17, 15, 16, 20, 16, 17, 15, 17, 18, 16, 16, 16, 18, 16, 14, 16, 18, 16, 17, 16, 16, 14, 15, 15, 15, 15, 14, 14, 14, 15, 14, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 140
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 139 120 [15, 17, 16, 16, 16, 14, 16, 16, 15, 15, 15, 16, 15, 14, 17, 16, 18, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 140
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 140 0 [19, 17, 15, 17, 16, 14, 18, 15, 14, 16, 15, 14, 17, 16, 15, 15, 16, 17, 15, 14, 16, 16, 15, 16, 15, 15, 15, 14, 18, 18, 15, 14, 17, 16, 16, 15, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 140 40 [16, 16, 15, 15, 15, 16, 18, 15, 15, 16, 14, 15, 16, 17, 18, 15, 16, 15, 16, 16, 16, 16, 15, 16, 16, 17, 17, 16, 17, 15, 15, 16, 15, 16, 18, 16, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 140 80 [15, 15, 16, 15, 15, 16, 16, 17, 17, 18, 17, 17, 16, 18, 18, 16, 14, 15, 15, 15, 15, 16, 15, 14, 15, 15, 15, 17, 14, 16, 15, 14, 16, 15, 15, 16, 16, 14, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 141
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 140 120 [14, 17, 19, 14, 15, 15, 15, 16, 20, 16, 16, 14, 17, 15, 14, 16, 17, 16, 18, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 141
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 141 0 [15, 17, 15, 17, 16, 16, 16, 16, 17, 17, 16, 15, 16, 17, 16, 14, 17, 17, 14, 15, 16, 15, 21, 14, 16, 14, 15, 18, 15, 16, 17, 15, 15, 14, 15, 17, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 141 40 [16, 16, 14, 15, 16, 16, 14, 15, 16, 15, 16, 17, 15, 15, 15, 15, 18, 18, 17, 19, 16, 13, 14, 17, 15, 17, 17, 15, 17, 14, 15, 15, 16, 15, 16, 16, 14, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 141 80 [15, 15, 16, 16, 17, 14, 15, 17, 15, 15, 16, 15, 14, 16, 17, 19, 15, 16, 15, 16, 16, 16, 15, 15, 16, 17, 15, 14, 15, 16, 17, 15, 16, 15, 16, 17, 15, 17, 14, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 142
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 141 120 [15, 17, 14, 15, 15, 17, 15, 17, 15, 15, 15, 14, 15, 16, 15, 15, 15, 14, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 142
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 142 0 [17, 16, 17, 18, 17, 16, 16, 18, 14, 16, 15, 15, 15, 17, 16, 17, 15, 13, 17, 16, 16, 15, 18, 16, 17, 15, 15, 15, 15, 15, 15, 18, 17, 16, 14, 15, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 65
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 142 40 [17, 16, 15, 14, 14, 16, 16, 16, 14, 17, 16, 17, 18, 18, 16, 16, 17, 16, 15, 14, 16, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h65 : y < 66
    · obtain rfl : y = 65 := by omega
      exact good_of_flags (n := 18) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h66 : y < 106
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 142 66 [14, 17, 17, 15, 15, 16, 15, 16, 14, 17, 15, 15, 14, 16, 16, 15, 15, 17, 16, 15, 15, 19, 15, 17, 19, 14, 15, 14, 16, 15, 18, 15, 17, 15, 16, 15, 15, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h106 : y < 143
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 142 106 [16, 14, 16, 15, 16, 15, 14, 16, 14, 16, 19, 17, 15, 15, 15, 17, 17, 18, 15, 15, 16, 16, 16, 16, 15, 18, 16, 16, 17, 15, 18, 15, 14, 13, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 143
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 143 0 [17, 18, 17, 17, 17, 15, 14, 14, 20, 16, 15, 15, 15, 16, 14, 17, 16, 14, 14, 15, 16, 17, 17, 16, 15, 14, 17, 15, 16, 15, 15, 17, 16, 19, 16, 18, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 143 40 [17, 15, 17, 15, 16, 18, 17, 15, 16, 16, 15, 16, 15, 16, 16, 18, 17, 17, 14, 15, 15, 16, 15, 19, 15, 17, 15, 14, 14, 16, 15, 15, 16, 15, 15, 17, 16, 20, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 143 80 [16, 16, 14, 15, 15, 15, 15, 16, 16, 15, 16, 17, 15, 15, 15, 17, 19, 16, 14, 14, 15, 16, 15, 15, 17, 15, 15, 18, 15, 15, 19, 16, 15, 14, 15, 14, 14, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 143 120 [16, 15, 16, 15, 17, 16, 16, 16, 15, 15, 17, 19, 18, 15, 15, 15, 14, 22, 17, 15, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 144
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 144 0 [17, 15, 18, 15, 16, 15, 15, 18, 16, 14, 15, 16, 15, 15, 13, 17, 16, 14, 15, 15, 17, 15, 15, 16, 15, 16, 16, 15, 16, 16, 17, 15, 16, 15, 17, 15, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 144 40 [17, 17, 15, 15, 16, 16, 16, 17, 16, 15, 18, 15, 16, 16, 16, 15, 16, 16, 14, 15, 16, 16, 21, 15, 15, 17, 16, 15, 16, 15, 14, 15, 18, 16, 16, 15, 17, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 144 80 [17, 17, 14, 14, 16, 14, 17, 18, 16, 16, 19, 15, 17, 15, 16, 16, 18, 17, 15, 19, 16, 17, 16, 15, 15, 15, 15, 17, 13, 17, 14, 16, 14, 15, 14, 17, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 145
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 144 120 [18, 16, 15, 15, 15, 17, 15, 14, 17, 15, 14, 16, 19, 16, 14, 16, 14, 15, 15, 16, 16, 14, 18, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 145
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 145 0 [15, 14, 14, 15, 16, 16, 15, 14, 16, 16, 15, 15, 19, 16, 18, 18, 15, 16, 16, 16, 16, 16, 17, 15, 17, 14, 15, 16, 14, 17, 16, 17, 18, 14, 17, 14, 15, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 145 40 [16, 15, 15, 15, 18, 15, 14, 15, 18, 16, 17, 16, 15, 16, 14, 17, 16, 15, 15, 16, 15, 17, 15, 14, 18, 16, 16, 17, 15, 16, 15, 15, 14, 18, 15, 16, 15, 20, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 145 80 [14, 15, 16, 17, 17, 16, 17, 15, 17, 15, 16, 15, 16, 15, 16, 15, 15, 17, 17, 17, 18, 15, 15, 14, 16, 14, 14, 17, 16, 17, 18, 17, 16, 17, 15, 14, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 146
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 145 120 [16, 15, 16, 17, 17, 16, 14, 17, 20, 16, 14, 16, 14, 15, 16, 15, 16, 15, 15, 14, 17, 17, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 146
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 146 0 [17, 16, 15, 18, 16, 18, 16, 15, 15, 15, 18, 18, 15, 14, 18, 15, 16, 16, 17, 15, 17, 15, 14, 16, 16, 15, 16, 14, 15, 18, 15, 20, 16, 16, 16, 16, 16, 14, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 146 40 [15, 15, 15, 15, 15, 16, 15, 16, 14, 17, 16, 16, 14, 16, 16, 14, 16, 15, 17, 16, 18, 14, 15, 18, 16, 15, 19, 20, 15, 16, 17, 17, 14, 14, 16, 16, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 146 80 [15, 15, 15, 16, 16, 15, 14, 15, 16, 15, 16, 17, 16, 15, 18, 15, 16, 14, 14, 17, 15, 15, 16, 14, 18, 16, 19, 15, 14, 15, 17, 17, 16, 14, 15, 17, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 147
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 146 120 [17, 16, 15, 16, 15, 14, 14, 17, 15, 15, 17, 16, 16, 17, 16, 17, 14, 14, 15, 18, 16, 17, 19, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 147
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 147 0 [19, 17, 16, 16, 15, 15, 15, 15, 15, 19, 16, 14, 16, 15, 14, 17, 16, 16, 15, 14, 15, 15, 17, 14, 15, 14, 16, 15, 18, 16, 14, 16, 16, 16, 17, 16, 15, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 147 40 [16, 15, 15, 16, 15, 16, 15, 16, 16, 15, 14, 16, 15, 16, 15, 15, 15, 15, 17, 16, 18, 17, 18, 16, 15, 17, 15, 16, 17, 15, 16, 16, 15, 20, 15, 14, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 147 80 [15, 17, 15, 16, 15, 15, 16, 15, 14, 16, 15, 16, 16, 17, 17, 16, 16, 15, 14, 14, 18, 17, 16, 15, 17, 16, 16, 15, 14, 15, 16, 16, 14, 17, 19, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 148
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 147 120 [17, 19, 19, 15, 17, 18, 16, 15, 16, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 15, 15, 15, 16, 16, 16, 14, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 148
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 148 0 [15, 18, 15, 15, 16, 15, 15, 16, 15, 16, 17, 16, 15, 14, 16, 18, 15, 15, 14, 16, 15, 18, 15, 17, 17, 15, 16, 15, 15, 15, 15, 17, 15, 16, 15, 17, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 148 40 [15, 15, 15, 16, 16, 15, 16, 15, 16, 15, 15, 18, 16, 15, 15, 17, 14, 16, 15, 16, 15, 14, 16, 14, 15, 16, 16, 18, 15, 16, 15, 16, 16, 14, 15, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 148 80 [15, 15, 16, 17, 15, 15, 15, 15, 19, 17, 14, 14, 16, 18, 15, 17, 15, 16, 14, 14, 15, 16, 18, 16, 16, 16, 15, 15, 16, 19, 17, 15, 19, 16, 15, 16, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 149
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 148 120 [16, 15, 15, 17, 15, 15, 16, 15, 15, 17, 14, 16, 20, 17, 17, 15, 15, 15, 17, 15, 16, 16, 14, 16, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 149
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 149 0 [17, 17, 17, 14, 16, 19, 16, 15, 14, 16, 15, 17, 15, 17, 14, 17, 16, 19, 15, 16, 20, 17, 18, 16, 16, 16, 18, 15, 15, 16, 17, 20, 17, 15, 15, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 149 40 [18, 16, 17, 14, 16, 15, 13, 16, 18, 16, 19, 16, 15, 15, 16, 17, 15, 14, 14, 16, 18, 16, 16, 17, 16, 16, 21, 15, 16, 15, 15, 15, 15, 16, 15, 16, 15, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 149 80 [16, 16, 17, 19, 17, 18, 15, 17, 16, 17, 17, 16, 18, 15, 15, 20, 15, 15, 17, 16, 15, 16, 15, 15, 17, 16, 18, 17, 14, 15, 15, 17, 16, 15, 16, 18, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 150
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 149 120 [17, 15, 15, 14, 15, 16, 15, 16, 18, 15, 15, 14, 16, 15, 15, 16, 15, 15, 14, 16, 15, 16, 16, 16, 16, 15, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 150
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 150 0 [19, 15, 17, 16, 15, 18, 17, 14, 16, 15, 15, 15, 16, 16, 15, 18, 17, 14, 15, 16, 17, 16, 14, 14, 18, 14, 17, 17, 17, 14, 16, 16, 15, 17, 17, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 150 40 [17, 18, 14, 16, 16, 14, 16, 15, 13, 16, 14, 16, 13, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 17, 15, 14, 18, 17, 16, 17, 16, 17, 14, 19, 13, 14, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 150 80 [15, 16, 16, 15, 15, 15, 17, 18, 15, 18, 17, 15, 17, 15, 15, 15, 17, 17, 15, 17, 16, 15, 18, 16, 16, 14, 16, 17, 15, 14, 16, 17, 16, 16, 15, 15, 17, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 151
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 150 120 [15, 16, 16, 17, 18, 15, 16, 14, 17, 16, 22, 14, 17, 16, 15, 15, 14, 16, 18, 17, 16, 15, 15, 15, 16, 15, 16, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
