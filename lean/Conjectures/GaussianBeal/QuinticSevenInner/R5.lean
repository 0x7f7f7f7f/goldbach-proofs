import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL5 : List Nat := [198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216]

set_option maxHeartbeats 0 in
theorem rowsOK5 : ∀ t ∈ rowsL5, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 198
    intro y hy hN
    by_cases h0 : y < 10
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 198 0 [18, 16, 15, 16, 17, 16, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h10 : y < 11
    · obtain rfl : y = 10 := by omega
      exact good_of_flags (n := 17) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h11 : y < 51
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 198 11 [18, 15, 15, 15, 17, 15, 15, 15, 18, 18, 15, 16, 14, 17, 15, 16, 14, 16, 16, 15, 16, 15, 15, 19, 14, 16, 16, 14, 15, 17, 19, 17, 17, 19, 17, 20, 17, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h51 : y < 91
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 198 51 [16, 18, 15, 16, 15, 18, 17, 19, 14, 15, 17, 14, 15, 16, 17, 16, 15, 17, 15, 14, 15, 15, 16, 15, 16, 16, 17, 16, 16, 16, 16, 15, 18, 16, 15, 18, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h91 : y < 107
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 198 91 [17, 16, 16, 14, 15, 15, 15, 17, 15, 15, 16, 17, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h107 : y < 108
    · obtain rfl : y = 107 := by omega
      exact good_of_flags (n := 17) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h108 : y < 148
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 198 108 [16, 16, 16, 16, 15, 15, 17, 15, 14, 17, 19, 17, 15, 14, 18, 15, 15, 18, 15, 18, 18, 16, 17, 17, 16, 14, 15, 16, 15, 16, 14, 16, 17, 17, 16, 18, 19, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h148 : y < 188
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 198 148 [18, 16, 15, 15, 15, 15, 18, 18, 16, 16, 17, 15, 16, 17, 15, 16, 14, 20, 16, 17, 18, 15, 16, 15, 14, 15, 16, 14, 15, 18, 15, 16, 16, 15, 14, 16, 21, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h188 : y < 199
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 198 188 [17, 14, 15, 15, 16, 15, 17, 16, 19, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 199
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 199 0 [14, 15, 15, 16, 17, 15, 18, 16, 17, 17, 15, 16, 16, 15, 14, 17, 19, 15, 16, 14, 15, 21, 16, 17, 15, 16, 16, 16, 19, 18, 16, 16, 17, 16, 17, 17, 16, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 199 40 [15, 16, 15, 16, 15, 17, 16, 16, 16, 15, 17, 15, 15, 16, 15, 15, 16, 17, 15, 15, 14, 13, 15, 16, 15, 17, 15, 15, 18, 15, 15, 17, 15, 16, 15, 18, 17, 16, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 199 80 [15, 16, 17, 15, 18, 16, 16, 15, 16, 17, 15, 16, 16, 17, 15, 14, 17, 22, 16, 14, 17, 16, 16, 16, 15, 14, 18, 18, 14, 15, 14, 17, 17, 15, 15, 17, 16, 15, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 199 120 [16, 16, 15, 15, 15, 16, 16, 15, 16, 19, 16, 15, 16, 17, 17, 15, 16, 15, 16, 15, 15, 21, 15, 16, 17, 16, 16, 16, 17, 14, 15, 17, 15, 15, 17, 17, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 199 160 [18, 15, 16, 17, 15, 16, 18, 16, 19, 15, 17, 16, 16, 16, 14, 16, 17, 17, 14, 19, 14, 16, 15, 16, 17, 16, 16, 14, 15, 15, 17, 18, 14, 15, 18, 16, 15, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 200
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 200 0 [20, 15, 15, 15, 16, 18, 14, 16, 14, 15, 16, 17, 14, 17, 15, 19, 16, 20, 16, 16, 15, 15, 16, 15, 15, 17, 15, 18, 15, 18, 16, 15, 18, 15, 16, 16, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 200 40 [15, 14, 16, 17, 17, 16, 16, 17, 15, 13, 14, 16, 15, 14, 17, 15, 15, 16, 16, 16, 20, 14, 15, 16, 15, 15, 15, 15, 14, 15, 15, 17, 14, 16, 16, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 200 80 [16, 14, 16, 17, 19, 15, 21, 20, 19, 16, 16, 14, 14, 16, 18, 17, 16, 16, 18, 18, 16, 15, 15, 16, 16, 18, 18, 16, 15, 15, 14, 15, 14, 21, 14, 16, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 200 120 [16, 16, 15, 15, 16, 14, 14, 17, 18, 16, 16, 18, 19, 15, 14, 18, 18, 16, 14, 17, 15, 18, 18, 17, 15, 13, 14, 20, 16, 17, 15, 17, 17, 15, 15, 15, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 200 160 [15, 15, 18, 18, 16, 17, 15, 15, 15, 17, 18, 14, 15, 16, 16, 16, 17, 15, 17, 15, 15, 16, 16, 15, 16, 14, 14, 17, 16, 15, 17, 16, 16, 16, 16, 14, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 201
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 200 200 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 201
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 201 0 [17, 16, 16, 16, 17, 14, 18, 16, 14, 15, 19, 15, 17, 17, 18, 18, 18, 15, 17, 15, 17, 16, 15, 16, 15, 14, 15, 16, 15, 18, 16, 14, 16, 17, 16, 14, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 201 40 [18, 18, 15, 16, 16, 17, 19, 15, 15, 19, 18, 16, 15, 15, 14, 16, 15, 18, 15, 15, 15, 17, 15, 17, 16, 18, 15, 15, 17, 19, 14, 15, 16, 14, 16, 17, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 201 80 [15, 16, 16, 14, 15, 14, 15, 16, 15, 15, 13, 17, 15, 16, 16, 16, 17, 18, 15, 17, 17, 17, 16, 16, 17, 15, 15, 16, 14, 16, 16, 17, 15, 15, 16, 14, 18, 18, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 201 120 [16, 15, 16, 14, 15, 15, 17, 16, 17, 15, 16, 16, 18, 15, 16, 19, 16, 15, 16, 15, 15, 17, 17, 15, 17, 17, 17, 17, 17, 15, 15, 16, 15, 15, 15, 15, 14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 201 160 [16, 16, 16, 16, 14, 17, 17, 17, 16, 16, 15, 15, 15, 15, 16, 17, 15, 17, 15, 14, 16, 17, 15, 17, 16, 16, 18, 16, 15, 19, 17, 18, 15, 14, 16, 14, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 202
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 201 200 [16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 202
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 202 0 [13, 17, 16, 15, 18, 18, 14, 15, 15, 18, 16, 17, 16, 16, 17, 19, 16, 15, 15, 14, 16, 15, 16, 16, 15, 15, 15, 13, 15, 15, 14, 16, 14, 17, 15, 18, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 202 40 [17, 16, 15, 16, 15, 16, 15, 16, 16, 17, 16, 16, 16, 16, 15, 17, 16, 18, 15, 17, 15, 15, 16, 15, 16, 15, 16, 17, 15, 20, 16, 20, 16, 17, 15, 15, 16, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 202 80 [14, 15, 16, 16, 17, 16, 15, 17, 15, 19, 16, 15, 14, 15, 15, 14, 16, 15, 15, 16, 16, 16, 17, 15, 15, 17, 14, 16, 15, 17, 15, 15, 15, 16, 16, 16, 17, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 202 120 [15, 17, 16, 15, 16, 16, 16, 18, 15, 16, 16, 15, 16, 16, 16, 16, 15, 18, 16, 15, 16, 15, 16, 18, 19, 16, 16, 15, 18, 13, 14, 15, 14, 17, 16, 19, 15, 21, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 202 160 [17, 15, 15, 15, 15, 16, 16, 15, 13, 15, 16, 17, 16, 18, 14, 17, 16, 15, 16, 16, 19, 15, 15, 16, 15, 17, 16, 17, 17, 15, 15, 16, 16, 16, 20, 17, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 203
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 202 200 [17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 203
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 203 0 [19, 16, 14, 14, 16, 16, 17, 16, 17, 15, 15, 17, 17, 15, 16, 15, 16, 15, 14, 15, 15, 14, 16, 17, 17, 16, 16, 15, 17, 15, 15, 15, 14, 16, 15, 15, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 203 40 [15, 17, 15, 13, 14, 14, 17, 16, 15, 15, 16, 16, 16, 15, 15, 16, 17, 17, 17, 15, 16, 16, 16, 14, 16, 15, 15, 16, 17, 16, 15, 14, 16, 15, 14, 15, 17, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 203 80 [17, 15, 15, 16, 17, 16, 14, 16, 15, 16, 14, 16, 16, 15, 14, 16, 14, 17, 15, 16, 16, 17, 15, 16, 14, 14, 17, 18, 16, 17, 16, 16, 17, 19, 15, 17, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 203 120 [16, 16, 18, 18, 15, 15, 16, 15, 16, 16, 15, 17, 17, 15, 16, 14, 17, 16, 14, 17, 16, 17, 14, 15, 15, 15, 15, 15, 14, 15, 16, 16, 15, 14, 15, 15, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 203 160 [15, 16, 16, 16, 16, 16, 17, 15, 15, 15, 15, 15, 16, 18, 16, 15, 18, 17, 17, 17, 16, 16, 18, 14, 16, 17, 17, 16, 17, 18, 16, 14, 16, 16, 16, 15, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 204
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 203 200 [13, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 204
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 204 0 [21, 16, 16, 15, 17, 15, 15, 15, 18, 15, 18, 16, 19, 18, 17, 16, 17, 17, 15, 15, 14, 15, 15, 15, 15, 15, 15, 19, 15, 16, 17, 15, 14, 17, 15, 17, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 204 40 [15, 16, 17, 16, 15, 16, 17, 14, 15, 15, 15, 15, 15, 16, 15, 16, 15, 17, 15, 17, 16, 17, 15, 14, 14, 16, 15, 15, 14, 15, 16, 17, 16, 15, 14, 16, 18, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 204 80 [16, 15, 16, 15, 15, 15, 16, 18, 15, 15, 15, 16, 17, 16, 17, 17, 16, 16, 14, 15, 19, 17, 18, 16, 15, 15, 15, 20, 18, 15, 17, 17, 15, 14, 16, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 204 120 [16, 15, 16, 15, 17, 17, 17, 16, 17, 15, 16, 14, 15, 14, 18, 15, 14, 16, 17, 18, 17, 15, 16, 16, 17, 15, 14, 14, 16, 17, 15, 14, 16, 15, 14, 16, 15, 16, 13, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 204 160 [20, 16, 14, 16, 15, 18, 15, 16, 15, 15, 15, 16, 15, 16, 15, 16, 14, 15, 15, 17, 15, 17, 15, 18, 16, 15, 15, 15, 17, 14, 16, 15, 15, 17, 15, 16, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 205
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 204 200 [16, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 205
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 205 0 [15, 17, 15, 14, 15, 15, 16, 16, 16, 15, 14, 16, 15, 17, 15, 16, 16, 15, 14, 17, 18, 15, 16, 16, 16, 16, 17, 19, 17, 19, 15, 17, 14, 17, 17, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 205 40 [16, 15, 17, 14, 15, 18, 15, 15, 15, 15, 16, 15, 14, 14, 16, 14, 15, 16, 15, 17, 15, 17, 16, 17, 16, 16, 16, 15, 15, 14, 17, 15, 15, 15, 16, 15, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 205 80 [17, 17, 16, 14, 17, 18, 15, 16, 16, 19, 16, 15, 15, 16, 14, 19, 15, 15, 19, 16, 14, 15, 16, 18, 14, 16, 17, 17, 15, 16, 17, 16, 14, 14, 15, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 205 120 [15, 15, 18, 15, 15, 14, 17, 18, 14, 15, 15, 17, 15, 17, 18, 14, 16, 16, 17, 15, 16, 16, 15, 16, 15, 17, 15, 16, 17, 16, 18, 15, 16, 20, 16, 16, 15, 14, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 205 160 [19, 16, 16, 17, 17, 15, 15, 16, 16, 16, 16, 15, 16, 17, 15, 16, 17, 18, 16, 15, 16, 16, 15, 14, 17, 19, 15, 16, 14, 16, 16, 16, 13, 14, 15, 17, 16, 15, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 206
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 205 200 [16, 17, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 206
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 206 0 [21, 15, 14, 14, 14, 16, 15, 17, 14, 17, 15, 15, 16, 15, 15, 15, 16, 16, 17, 17, 17, 17, 18, 18, 16, 15, 16, 18, 16, 24, 16, 17, 16, 16, 16, 15, 14, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 206 40 [16, 15, 17, 16, 14, 17, 15, 16, 18, 17, 18, 15, 15, 15, 16, 18, 17, 16, 16, 13, 16, 16, 17, 17, 17, 17, 15, 15, 15, 16, 16, 15, 16, 16, 16, 16, 15, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 206 80 [15, 16, 18, 19, 17, 16, 15, 15, 15, 14, 15, 16, 16, 16, 15, 16, 16, 14, 16, 17, 17, 16, 15, 15, 16, 16, 15, 17, 16, 15, 15, 15, 15, 16, 14, 16, 15, 20, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 206 120 [16, 16, 17, 16, 15, 15, 15, 17, 18, 15, 16, 15, 16, 16, 15, 14, 16, 15, 15, 14, 17, 15, 15, 18, 17, 15, 15, 13, 18, 17, 15, 15, 15, 17, 17, 14, 18, 15, 13, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 206 160 [16, 19, 16, 19, 16, 15, 15, 15, 16, 16, 15, 16, 16, 17, 17, 15, 16, 17, 14, 18, 15, 17, 15, 19, 14, 15, 14, 14, 17, 16, 15, 15, 18, 15, 14, 17, 15, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 207
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 206 200 [15, 16, 14, 16, 19, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 207
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 207 0 [19, 17, 16, 16, 13, 18, 15, 16, 14, 15, 17, 16, 15, 15, 18, 16, 22, 16, 17, 15, 18, 14, 16, 17, 14, 15, 16, 16, 16, 15, 15, 17, 15, 15, 19, 14, 18, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 207 40 [15, 16, 16, 17, 15, 15, 15, 14, 17, 15, 21, 15, 16, 14, 15, 15, 17, 13, 16, 17, 16, 16, 19, 17, 18, 14, 18, 15, 17, 17, 15, 15, 17, 16, 16, 14, 19, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 207 80 [17, 16, 16, 15, 19, 17, 16, 16, 16, 15, 20, 17, 15, 15, 15, 15, 17, 17, 15, 20, 14, 15, 15, 14, 16, 14, 15, 15, 15, 15, 14, 16, 15, 17, 17, 17, 16, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 207 120 [16, 15, 15, 15, 15, 17, 17, 16, 18, 16, 16, 19, 18, 16, 17, 15, 15, 17, 15, 15, 16, 15, 16, 17, 16, 15, 19, 14, 16, 17, 16, 15, 16, 15, 17, 17, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 207 160 [16, 15, 15, 14, 14, 17, 15, 17, 15, 18, 15, 17, 17, 17, 15, 16, 16, 18, 15, 16, 14, 16, 18, 17, 15, 17, 15, 16, 17, 16, 17, 19, 14, 16, 16, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 208
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 207 200 [16, 16, 16, 18, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 208
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 208 0 [17, 16, 16, 16, 15, 16, 17, 15, 17, 16, 15, 14, 17, 17, 15, 15, 17, 17, 15, 15, 16, 16, 18, 16, 16, 16, 15, 15, 17, 17, 14, 17, 16, 16, 19, 14, 15, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 208 40 [17, 15, 15, 15, 16, 17, 14, 14, 15, 15, 17, 16, 20, 19, 15, 15, 16, 14, 17, 16, 16, 16, 17, 17, 16, 17, 15, 16, 17, 16, 15, 16, 17, 14, 15, 13, 17, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 208 80 [17, 15, 15, 17, 16, 15, 15, 15, 16, 15, 16, 16, 17, 17, 18, 15, 14, 15, 15, 13, 17, 17, 15, 14, 17, 15, 16, 15, 15, 16, 15, 16, 15, 20, 15, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 144
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 208 120 [15, 16, 22, 19, 15, 15, 15, 16, 16, 17, 17, 16, 15, 14, 16, 16, 13, 16, 15, 15, 16, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h144 : y < 145
    · obtain rfl : y = 144 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h145 : y < 185
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 208 145 [14, 16, 17, 15, 15, 16, 15, 15, 17, 15, 16, 15, 15, 14, 15, 18, 16, 18, 16, 15, 15, 16, 20, 15, 15, 15, 15, 14, 18, 16, 17, 16, 17, 15, 16, 19, 16, 15, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h185 : y < 209
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 208 185 [16, 17, 17, 15, 16, 16, 16, 15, 20, 17, 17, 14, 13, 15, 18, 16, 15, 16, 15, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 209
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 209 0 [15, 17, 15, 15, 17, 18, 15, 15, 15, 17, 17, 15, 16, 16, 16, 14, 15, 16, 15, 17, 15, 16, 16, 17, 17, 15, 15, 16, 16, 16, 14, 15, 16, 16, 16, 15, 17, 19, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 209 40 [16, 15, 19, 14, 15, 15, 15, 16, 16, 15, 14, 16, 17, 15, 15, 16, 15, 17, 16, 15, 19, 15, 17, 16, 15, 20, 17, 16, 15, 15, 17, 16, 17, 16, 16, 15, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 209 80 [17, 17, 17, 15, 14, 15, 15, 14, 15, 15, 16, 14, 16, 16, 18, 17, 14, 16, 16, 18, 15, 16, 14, 16, 14, 19, 19, 16, 16, 17, 16, 17, 16, 15, 17, 13, 18, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 209 120 [15, 18, 17, 15, 17, 14, 18, 14, 17, 15, 15, 18, 16, 16, 16, 15, 15, 15, 18, 17, 15, 16, 15, 17, 17, 15, 16, 15, 14, 15, 17, 18, 23, 17, 17, 16, 18, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 209 160 [15, 16, 16, 16, 17, 16, 17, 14, 16, 15, 16, 16, 19, 16, 17, 15, 15, 16, 16, 16, 18, 16, 15, 16, 16, 16, 15, 17, 19, 17, 16, 15, 15, 17, 15, 15, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 210
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 209 200 [15, 14, 15, 20, 15, 18, 14, 18, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 210
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 210 0 [19, 16, 16, 14, 16, 15, 16, 18, 15, 16, 19, 15, 14, 14, 15, 15, 19, 16, 15, 18, 17, 16, 19, 18, 15, 16, 16, 18, 16, 16, 15, 15, 15, 17, 15, 17, 16, 15, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 210 40 [15, 15, 15, 16, 15, 14, 15, 15, 16, 15, 16, 17, 16, 16, 15, 15, 17, 16, 17, 14, 15, 18, 15, 14, 15, 15, 16, 18, 15, 15, 14, 15, 19, 16, 16, 16, 19, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 210 80 [17, 16, 17, 15, 16, 16, 15, 15, 14, 18, 16, 17, 16, 18, 16, 15, 16, 15, 14, 17, 18, 16, 16, 16, 16, 17, 15, 16, 17, 19, 15, 15, 18, 15, 15, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 210 120 [14, 15, 15, 19, 14, 17, 14, 16, 20, 16, 17, 14, 17, 15, 19, 17, 16, 15, 17, 15, 13, 15, 16, 16, 16, 16, 16, 15, 17, 15, 16, 16, 16, 15, 16, 15, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 210 160 [17, 19, 15, 15, 14, 16, 16, 15, 14, 15, 16, 16, 16, 15, 16, 15, 15, 15, 17, 17, 16, 16, 15, 15, 18, 15, 15, 15, 17, 16, 16, 16, 14, 15, 17, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 211
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 210 200 [20, 14, 15, 16, 16, 16, 15, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 211
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 211 0 [20, 15, 15, 15, 17, 17, 17, 16, 18, 15, 16, 15, 16, 15, 15, 15, 18, 17, 16, 15, 16, 16, 14, 16, 16, 16, 16, 16, 18, 16, 15, 16, 17, 18, 17, 15, 16, 18, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 211 40 [15, 16, 18, 15, 16, 17, 15, 15, 15, 15, 16, 15, 15, 18, 15, 18, 15, 15, 16, 15, 16, 17, 16, 17, 15, 14, 16, 16, 15, 16, 18, 17, 15, 20, 17, 15, 16, 16, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 211 80 [15, 15, 18, 16, 14, 15, 19, 18, 18, 17, 17, 16, 16, 18, 16, 15, 16, 16, 16, 17, 14, 15, 16, 17, 18, 15, 15, 15, 17, 15, 18, 16, 15, 14, 15, 14, 15, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 211 120 [14, 16, 18, 13, 14, 17, 14, 15, 16, 16, 16, 14, 15, 14, 15, 13, 16, 15, 15, 15, 17, 13, 15, 17, 18, 15, 16, 17, 15, 17, 17, 16, 15, 15, 16, 17, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 211 160 [15, 15, 15, 16, 15, 17, 15, 15, 16, 16, 16, 18, 15, 16, 16, 15, 16, 18, 16, 15, 16, 14, 17, 16, 15, 15, 17, 17, 15, 17, 15, 16, 15, 14, 15, 17, 13, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 212
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 211 200 [16, 16, 15, 16, 15, 16, 14, 17, 15, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 212
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 212 0 [16, 16, 14, 17, 15, 14, 15, 17, 17, 15, 16, 16, 15, 15, 15, 18, 16, 17, 18, 15, 16, 14, 15, 17, 18, 16, 20, 16, 16, 19, 14, 15, 18, 15, 16, 14, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 212 40 [14, 13, 15, 15, 18, 18, 15, 17, 15, 15, 15, 14, 14, 17, 15, 15, 18, 16, 14, 16, 17, 16, 17, 15, 15, 16, 14, 15, 14, 15, 17, 15, 15, 16, 16, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 212 80 [18, 16, 16, 17, 15, 15, 15, 15, 17, 16, 18, 14, 15, 17, 17, 17, 16, 14, 17, 17, 15, 15, 15, 14, 17, 17, 15, 16, 15, 15, 15, 16, 16, 15, 16, 17, 17, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 212 120 [15, 18, 16, 17, 18, 16, 17, 16, 14, 15, 15, 16, 16, 15, 15, 15, 18, 19, 15, 16, 17, 14, 17, 14, 15, 15, 18, 14, 15, 16, 15, 19, 13, 15, 16, 17, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 212 160 [15, 16, 16, 15, 14, 14, 16, 15, 16, 16, 16, 15, 16, 14, 15, 15, 17, 15, 16, 15, 17, 15, 16, 16, 19, 14, 15, 17, 18, 16, 16, 18, 17, 14, 18, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 213
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 212 200 [19, 16, 17, 15, 15, 15, 15, 17, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 213
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 213 0 [19, 15, 16, 17, 15, 15, 17, 16, 17, 14, 18, 24, 16, 16, 15, 16, 16, 17, 16, 15, 18, 15, 17, 17, 16, 15, 17, 17, 15, 14, 16, 15, 14, 15, 16, 15, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 213 40 [15, 15, 15, 15, 15, 15, 16, 15, 15, 15, 19, 15, 15, 15, 14, 17, 15, 15, 15, 16, 17, 20, 17, 15, 17, 15, 17, 19, 18, 15, 15, 15, 16, 17, 15, 16, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 213 80 [18, 19, 16, 16, 19, 17, 17, 14, 17, 16, 15, 14, 16, 14, 16, 15, 16, 16, 15, 15, 16, 17, 15, 16, 15, 15, 14, 16, 16, 15, 16, 19, 17, 15, 16, 17, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 213 120 [17, 15, 19, 15, 16, 14, 15, 18, 17, 17, 16, 16, 17, 15, 16, 16, 15, 17, 14, 16, 18, 15, 16, 15, 19, 16, 15, 17, 14, 15, 16, 15, 16, 16, 15, 16, 20, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 213 160 [17, 16, 14, 15, 15, 17, 14, 17, 16, 17, 15, 16, 16, 14, 16, 15, 15, 15, 17, 16, 18, 18, 15, 17, 15, 15, 15, 17, 17, 16, 15, 16, 14, 17, 15, 17, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 214
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 213 200 [16, 14, 17, 14, 15, 16, 19, 14, 17, 15, 17, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 214
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 214 0 [17, 16, 15, 19, 16, 16, 15, 16, 18, 14, 15, 15, 16, 15, 16, 15, 18, 18, 15, 15, 18, 18, 15, 17, 16, 14, 14, 16, 16, 15, 15, 15, 14, 17, 15, 14, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 214 40 [15, 15, 16, 15, 14, 16, 15, 15, 15, 15, 15, 18, 15, 17, 15, 16, 20, 15, 15, 15, 14, 16, 15, 15, 16, 18, 15, 16, 19, 16, 14, 18, 15, 16, 16, 15, 18, 16, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 214 80 [15, 15, 17, 17, 15, 15, 15, 14, 19, 16, 17, 15, 14, 16, 16, 16, 15, 16, 15, 16, 15, 16, 14, 17, 16, 15, 15, 15, 16, 17, 18, 16, 14, 15, 16, 17, 15, 17, 19, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 214 120 [18, 14, 18, 14, 15, 18, 16, 18, 16, 16, 16, 14, 17, 17, 16, 15, 14, 15, 15, 14, 14, 14, 15, 16, 16, 16, 15, 15, 17, 17, 15, 13, 15, 17, 16, 15, 16, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 214 160 [16, 18, 15, 16, 14, 18, 14, 18, 15, 14, 19, 16, 15, 18, 15, 16, 17, 17, 17, 18, 16, 14, 15, 17, 16, 17, 16, 16, 18, 17, 17, 15, 15, 16, 17, 16, 17, 14, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 215
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 214 200 [14, 17, 13, 14, 16, 17, 16, 16, 15, 14, 15, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 215
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 215 0 [15, 17, 15, 15, 17, 15, 14, 18, 15, 15, 17, 15, 15, 18, 16, 18, 15, 21, 16, 16, 16, 15, 16, 15, 15, 20, 16, 18, 15, 18, 14, 14, 19, 15, 16, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 215 40 [15, 15, 17, 18, 16, 16, 15, 16, 15, 16, 15, 14, 18, 15, 15, 16, 18, 16, 18, 15, 17, 18, 16, 15, 16, 16, 16, 15, 17, 15, 17, 14, 16, 15, 13, 17, 15, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 215 80 [14, 14, 14, 17, 17, 18, 15, 17, 16, 18, 17, 14, 14, 17, 16, 17, 16, 14, 17, 14, 17, 15, 14, 16, 15, 16, 17, 15, 17, 14, 14, 15, 15, 16, 16, 16, 20, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 215 120 [17, 16, 16, 17, 15, 15, 17, 16, 15, 17, 15, 19, 15, 18, 16, 14, 16, 15, 17, 17, 15, 16, 15, 15, 17, 16, 15, 18, 15, 18, 15, 18, 17, 15, 18, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 215 160 [15, 17, 14, 16, 15, 17, 17, 16, 15, 17, 17, 17, 15, 14, 14, 16, 15, 15, 15, 20, 17, 15, 18, 16, 18, 14, 15, 16, 16, 19, 15, 15, 15, 15, 15, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 216
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 215 200 [16, 15, 16, 19, 15, 20, 15, 19, 17, 18, 18, 17, 19, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 216
    intro y hy hN
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 19) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 41
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 216 1 [19, 16, 16, 17, 16, 16, 15, 15, 14, 16, 15, 17, 15, 16, 19, 15, 15, 16, 17, 16, 16, 16, 15, 15, 17, 16, 19, 19, 16, 15, 14, 16, 20, 16, 16, 20, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h41 : y < 81
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 216 41 [18, 16, 16, 17, 16, 19, 16, 14, 15, 14, 14, 16, 15, 14, 16, 15, 15, 17, 15, 15, 19, 16, 14, 15, 15, 17, 16, 15, 20, 16, 18, 15, 19, 14, 15, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 121
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 216 81 [16, 14, 17, 15, 15, 15, 16, 18, 16, 17, 16, 15, 15, 17, 16, 15, 16, 18, 15, 18, 15, 20, 15, 17, 14, 15, 16, 16, 15, 17, 16, 15, 16, 15, 17, 16, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 161
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 216 121 [18, 16, 15, 17, 15, 14, 16, 15, 16, 19, 15, 18, 14, 17, 14, 15, 15, 17, 19, 16, 15, 16, 15, 15, 16, 15, 16, 16, 16, 16, 16, 17, 17, 15, 16, 15, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 201
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 216 161 [17, 19, 18, 15, 17, 16, 15, 17, 14, 16, 18, 16, 17, 15, 15, 14, 15, 15, 16, 15, 15, 15, 16, 16, 16, 15, 15, 16, 17, 14, 16, 16, 14, 15, 16, 15, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 217
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 216 201 [19, 15, 16, 16, 16, 14, 16, 17, 15, 15, 17, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
