import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL6 : List Nat := [217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235]

set_option maxHeartbeats 0 in
theorem rowsOK6 : ∀ t ∈ rowsL6, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 217
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 217 0 [16, 16, 15, 16, 17, 17, 16, 15, 15, 15, 16, 16, 15, 16, 17, 15, 15, 18, 15, 15, 16, 18, 17, 16, 15, 14, 16, 14, 16, 18, 15, 16, 16, 17, 15, 18, 17, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 217 40 [15, 17, 17, 16, 16, 16, 16, 15, 15, 14, 15, 17, 15, 16, 16, 16, 18, 14, 15, 15, 16, 13, 15, 16, 17, 14, 17, 16, 17, 16, 16, 14, 19, 14, 17, 18, 21, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 217 80 [15, 16, 17, 17, 15, 15, 15, 14, 15, 21, 19, 18, 16, 16, 16, 17, 15, 18, 16, 16, 15, 16, 17, 14, 15, 16, 16, 16, 14, 15, 15, 16, 17, 15, 14, 17, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 217 120 [16, 16, 16, 15, 15, 16, 17, 16, 16, 16, 16, 17, 18, 15, 14, 16, 15, 15, 15, 18, 14, 14, 15, 16, 16, 16, 16, 17, 16, 14, 16, 15, 16, 17, 16, 16, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 217 160 [17, 15, 16, 15, 14, 16, 19, 15, 17, 14, 19, 15, 17, 15, 15, 15, 18, 16, 15, 14, 17, 16, 15, 16, 14, 16, 14, 16, 16, 16, 16, 15, 15, 16, 16, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 218
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 217 200 [16, 15, 15, 18, 16, 18, 18, 18, 18, 15, 14, 17, 16, 17, 15, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 218
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 218 0 [16, 15, 16, 16, 17, 16, 14, 18, 15, 15, 16, 15, 15, 16, 16, 14, 15, 14, 16, 18, 16, 16, 15, 13, 15, 14, 14, 15, 16, 15, 16, 15, 16, 16, 16, 14, 14, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 218 40 [16, 15, 15, 17, 15, 15, 15, 16, 19, 15, 16, 17, 18, 16, 15, 16, 17, 15, 14, 15, 18, 15, 18, 15, 15, 17, 15, 17, 15, 14, 15, 16, 16, 16, 16, 15, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 218 80 [16, 15, 16, 16, 14, 16, 15, 14, 15, 17, 18, 15, 14, 15, 18, 17, 13, 16, 16, 15, 17, 16, 15, 16, 14, 15, 14, 16, 16, 16, 18, 15, 16, 16, 15, 16, 17, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 218 120 [16, 14, 15, 15, 15, 19, 17, 14, 18, 14, 15, 15, 16, 20, 15, 15, 14, 16, 14, 17, 14, 17, 16, 15, 18, 20, 17, 15, 15, 15, 19, 17, 17, 16, 15, 15, 17, 14, 19, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 218 160 [15, 15, 17, 15, 15, 16, 16, 15, 15, 15, 16, 15, 19, 16, 16, 16, 14, 17, 17, 15, 15, 15, 17, 14, 15, 15, 14, 17, 17, 16, 15, 15, 16, 20, 15, 14, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 219
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 218 200 [17, 17, 15, 14, 15, 18, 14, 14, 15, 15, 16, 16, 15, 14, 18, 15, 14, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 219
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 219 0 [17, 17, 16, 16, 16, 17, 16, 16, 16, 19, 16, 13, 15, 16, 14, 16, 18, 17, 15, 14, 14, 17, 17, 16, 15, 16, 15, 16, 15, 15, 16, 16, 18, 18, 15, 15, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 219 40 [15, 16, 15, 15, 16, 19, 17, 16, 15, 15, 13, 15, 17, 17, 15, 15, 15, 14, 15, 15, 16, 18, 15, 18, 15, 16, 15, 18, 16, 17, 15, 15, 14, 18, 16, 16, 14, 18, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 219 80 [16, 14, 15, 16, 17, 17, 16, 15, 15, 15, 16, 15, 16, 17, 16, 17, 15, 15, 13, 13, 17, 15, 15, 15, 17, 16, 17, 15, 14, 15, 16, 16, 17, 16, 16, 16, 17, 15, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 219 120 [17, 16, 17, 15, 15, 14, 16, 16, 17, 16, 16, 16, 15, 15, 15, 18, 18, 17, 16, 15, 15, 15, 17, 18, 16, 15, 16, 16, 15, 14, 16, 16, 15, 15, 15, 16, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 219 160 [15, 16, 16, 14, 15, 16, 17, 16, 15, 14, 16, 16, 14, 15, 17, 18, 16, 17, 18, 16, 15, 16, 16, 19, 17, 15, 15, 16, 17, 16, 17, 16, 16, 17, 14, 15, 17, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 220
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 219 200 [15, 17, 14, 15, 16, 17, 15, 14, 16, 17, 15, 17, 16, 15, 15, 16, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 220
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 220 0 [21, 16, 19, 16, 16, 18, 16, 16, 15, 15, 16, 19, 15, 15, 14, 14, 16, 16, 16, 14, 16, 16, 16, 15, 16, 16, 19, 15, 18, 16, 17, 16, 18, 16, 15, 15, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 220 40 [15, 16, 16, 16, 15, 16, 16, 14, 16, 15, 19, 15, 16, 17, 15, 15, 16, 14, 17, 16, 14, 16, 15, 16, 16, 14, 17, 14, 17, 17, 16, 21, 16, 15, 15, 16, 15, 17, 22, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 220 80 [16, 16, 14, 16, 18, 15, 16, 17, 15, 16, 17, 16, 14, 17, 16, 14, 15, 16, 16, 17, 13, 14, 16, 16, 16, 17, 15, 15, 15, 15, 15, 15, 15, 16, 15, 15, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 220 120 [15, 16, 16, 15, 16, 15, 15, 16, 16, 15, 15, 16, 16, 18, 16, 17, 15, 15, 15, 16, 15, 16, 15, 16, 15, 18, 14, 16, 14, 15, 16, 16, 15, 16, 16, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 220 160 [18, 15, 16, 17, 15, 17, 15, 15, 14, 15, 18, 16, 17, 16, 15, 15, 16, 15, 16, 15, 14, 18, 16, 15, 14, 16, 15, 15, 16, 14, 15, 16, 17, 16, 16, 16, 18, 21, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 221
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 220 200 [17, 16, 17, 15, 15, 15, 16, 16, 14, 15, 16, 15, 16, 15, 16, 14, 17, 15, 17, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 221
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 221 0 [17, 16, 16, 15, 15, 15, 15, 15, 14, 16, 15, 15, 16, 15, 16, 15, 19, 15, 16, 16, 16, 16, 17, 17, 18, 16, 15, 16, 15, 15, 15, 16, 16, 14, 17, 16, 15, 20, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 221 40 [17, 17, 17, 20, 18, 19, 15, 16, 17, 15, 14, 14, 16, 15, 17, 17, 15, 15, 16, 15, 16, 15, 17, 14, 14, 18, 15, 16, 14, 15, 17, 20, 15, 17, 14, 16, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 221 80 [16, 17, 18, 17, 17, 19, 15, 15, 16, 18, 17, 17, 17, 15, 15, 15, 14, 15, 17, 16, 19, 15, 15, 15, 16, 16, 15, 15, 16, 16, 15, 16, 14, 18, 15, 14, 15, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 221 120 [17, 17, 16, 15, 16, 15, 17, 15, 17, 14, 14, 16, 15, 15, 17, 16, 18, 15, 18, 15, 16, 15, 14, 17, 17, 16, 21, 15, 15, 16, 16, 17, 15, 17, 15, 14, 17, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 221 160 [16, 19, 17, 16, 16, 16, 15, 15, 17, 15, 19, 17, 15, 15, 16, 15, 18, 16, 15, 18, 16, 15, 15, 17, 15, 14, 15, 15, 16, 17, 16, 16, 16, 16, 14, 20, 16, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 222
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 221 200 [15, 16, 15, 16, 15, 16, 15, 18, 15, 14, 17, 15, 15, 16, 15, 16, 16, 15, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 222
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 222 0 [16, 16, 16, 15, 14, 16, 16, 16, 15, 15, 15, 17, 15, 18, 14, 15, 15, 16, 13, 15, 16, 16, 18, 17, 16, 15, 15, 18, 16, 16, 16, 16, 16, 15, 15, 17, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 222 40 [18, 15, 14, 14, 16, 16, 16, 15, 16, 16, 18, 16, 15, 17, 16, 16, 15, 16, 14, 15, 16, 15, 17, 15, 15, 15, 18, 14, 15, 14, 16, 15, 16, 16, 16, 13, 17, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 222 80 [16, 15, 17, 16, 16, 14, 18, 15, 17, 15, 17, 20, 16, 15, 18, 18, 17, 16, 14, 15, 17, 15, 17, 15, 14, 17, 17, 15, 16, 16, 15, 16, 16, 16, 14, 15, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 222 120 [15, 15, 15, 16, 17, 18, 16, 17, 15, 15, 15, 15, 15, 19, 15, 17, 14, 16, 16, 17, 14, 16, 16, 15, 15, 16, 16, 16, 15, 18, 16, 16, 15, 15, 16, 16, 18, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 222 160 [15, 17, 16, 15, 16, 15, 16, 18, 15, 15, 14, 17, 17, 14, 16, 16, 15, 16, 14, 14, 15, 16, 16, 17, 19, 14, 15, 14, 15, 18, 15, 15, 15, 14, 17, 16, 19, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 223
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 222 200 [16, 20, 15, 17, 16, 14, 16, 15, 17, 15, 17, 15, 17, 15, 17, 16, 18, 16, 16, 17, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 223
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 223 0 [19, 15, 17, 15, 15, 16, 15, 15, 18, 16, 17, 15, 16, 15, 15, 18, 16, 17, 16, 17, 15, 17, 16, 19, 14, 15, 18, 17, 18, 14, 15, 16, 14, 17, 17, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 223 40 [14, 16, 15, 15, 15, 16, 16, 17, 18, 16, 15, 16, 15, 17, 15, 17, 17, 15, 14, 15, 16, 17, 15, 14, 16, 19, 16, 15, 13, 16, 15, 15, 15, 17, 14, 15, 17, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 223 80 [15, 17, 15, 15, 16, 16, 16, 16, 18, 16, 15, 17, 17, 15, 16, 15, 16, 15, 14, 16, 17, 16, 16, 16, 15, 15, 17, 16, 15, 15, 16, 15, 17, 16, 15, 14, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 223 120 [16, 17, 18, 15, 17, 15, 15, 16, 16, 17, 15, 15, 16, 16, 16, 14, 14, 16, 17, 18, 15, 17, 18, 16, 16, 16, 15, 16, 15, 17, 17, 14, 15, 16, 15, 15, 17, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 223 160 [16, 17, 15, 14, 15, 16, 15, 15, 16, 16, 16, 14, 15, 18, 15, 16, 17, 15, 15, 17, 15, 16, 16, 16, 15, 16, 15, 18, 16, 16, 15, 17, 15, 19, 18, 17, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 224
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 223 200 [16, 14, 15, 16, 17, 16, 19, 16, 16, 16, 16, 17, 15, 16, 15, 15, 14, 16, 15, 17, 14, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 224
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 224 0 [15, 18, 15, 15, 15, 16, 15, 15, 16, 16, 15, 17, 16, 16, 15, 15, 17, 17, 15, 17, 16, 15, 16, 18, 15, 16, 15, 18, 15, 17, 15, 16, 17, 16, 16, 15, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 224 40 [16, 14, 16, 15, 13, 15, 16, 15, 15, 16, 14, 16, 17, 15, 15, 21, 17, 15, 17, 14, 19, 16, 17, 17, 15, 17, 16, 15, 17, 15, 16, 16, 15, 16, 15, 16, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 224 80 [16, 15, 16, 16, 18, 15, 18, 17, 15, 15, 15, 14, 15, 15, 14, 15, 15, 14, 15, 18, 15, 14, 15, 18, 14, 14, 17, 15, 17, 17, 17, 17, 16, 18, 15, 17, 17, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 224 120 [15, 18, 15, 18, 14, 16, 14, 15, 16, 16, 15, 17, 17, 15, 15, 14, 17, 16, 17, 15, 18, 18, 15, 15, 18, 14, 17, 15, 15, 15, 17, 15, 18, 17, 16, 15, 16, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 224 160 [15, 16, 14, 17, 16, 15, 16, 14, 18, 21, 14, 15, 15, 15, 17, 15, 17, 17, 15, 18, 16, 15, 15, 16, 19, 16, 16, 17, 15, 19, 15, 15, 16, 17, 16, 16, 16, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 225
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 224 200 [15, 15, 16, 15, 15, 16, 16, 16, 14, 15, 16, 15, 15, 13, 14, 18, 17, 17, 15, 15, 17, 17, 21, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 225
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 225 0 [14, 17, 18, 16, 16, 17, 15, 16, 17, 16, 15, 16, 15, 15, 14, 16, 17, 18, 15, 14, 15, 15, 17, 16, 14, 14, 16, 17, 15, 16, 15, 15, 16, 15, 15, 19, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 225 40 [16, 15, 15, 15, 16, 15, 18, 15, 17, 16, 15, 14, 14, 17, 15, 15, 16, 15, 18, 15, 15, 15, 17, 15, 16, 17, 17, 15, 14, 16, 16, 16, 16, 16, 16, 15, 15, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 225 80 [14, 15, 15, 16, 14, 15, 15, 16, 17, 16, 17, 15, 15, 16, 16, 15, 16, 15, 15, 16, 15, 16, 15, 15, 15, 17, 16, 15, 16, 15, 18, 16, 16, 15, 15, 15, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 225 120 [17, 17, 15, 16, 19, 19, 17, 16, 17, 15, 16, 16, 16, 16, 16, 16, 16, 14, 16, 16, 14, 14, 14, 15, 15, 15, 15, 15, 16, 16, 15, 15, 14, 15, 17, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 225 160 [14, 16, 16, 16, 15, 14, 18, 15, 15, 16, 15, 17, 15, 16, 14, 16, 17, 16, 16, 16, 15, 15, 18, 15, 17, 17, 15, 15, 16, 16, 15, 16, 17, 14, 15, 15, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 226
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 225 200 [17, 15, 16, 19, 15, 14, 17, 16, 14, 15, 17, 16, 17, 15, 16, 14, 14, 14, 15, 14, 16, 16, 17, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 226
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 226 0 [15, 14, 15, 17, 16, 16, 17, 15, 15, 15, 16, 16, 16, 14, 17, 18, 15, 15, 19, 16, 15, 15, 17, 16, 15, 17, 15, 14, 16, 15, 15, 15, 16, 17, 16, 17, 16, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 226 40 [16, 18, 14, 15, 16, 19, 17, 16, 17, 15, 16, 16, 14, 16, 14, 16, 16, 15, 16, 16, 15, 16, 15, 15, 17, 18, 14, 19, 15, 15, 14, 14, 17, 15, 16, 15, 17, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 226 80 [16, 14, 19, 14, 16, 15, 16, 14, 16, 16, 15, 14, 16, 14, 15, 15, 16, 15, 17, 15, 16, 17, 15, 16, 16, 18, 16, 16, 14, 15, 15, 14, 15, 14, 15, 16, 20, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 226 120 [16, 15, 15, 15, 16, 17, 14, 15, 15, 16, 16, 16, 17, 15, 17, 16, 17, 16, 16, 16, 17, 15, 16, 15, 13, 16, 16, 17, 16, 16, 16, 15, 15, 14, 15, 18, 17, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 226 160 [16, 15, 16, 15, 16, 16, 17, 15, 20, 16, 15, 15, 16, 16, 15, 16, 17, 17, 15, 15, 16, 15, 17, 16, 15, 15, 14, 14, 15, 16, 16, 15, 14, 17, 16, 16, 16, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 227
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 226 200 [15, 15, 15, 14, 16, 15, 16, 16, 15, 14, 15, 17, 16, 15, 15, 14, 17, 17, 14, 16, 16, 17, 16, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 227
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 227 0 [16, 16, 14, 14, 16, 15, 16, 16, 14, 15, 16, 17, 14, 17, 15, 16, 15, 15, 16, 15, 18, 15, 19, 16, 15, 16, 16, 19, 16, 16, 16, 16, 19, 16, 16, 16, 17, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 227 40 [15, 14, 19, 16, 16, 16, 14, 15, 15, 14, 15, 14, 16, 15, 17, 16, 15, 16, 16, 15, 16, 15, 16, 15, 14, 15, 23, 15, 15, 14, 16, 15, 15, 16, 16, 17, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 227 80 [15, 14, 15, 15, 15, 15, 16, 16, 14, 15, 17, 15, 16, 16, 15, 17, 16, 17, 15, 16, 15, 15, 14, 20, 16, 17, 14, 17, 15, 16, 15, 18, 14, 15, 17, 15, 15, 20, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 227 120 [15, 15, 16, 16, 15, 16, 17, 15, 15, 15, 14, 15, 16, 17, 15, 17, 16, 15, 16, 17, 15, 18, 15, 17, 16, 16, 14, 16, 15, 17, 15, 18, 15, 17, 16, 18, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 227 160 [14, 18, 16, 13, 17, 18, 15, 15, 15, 14, 15, 15, 17, 16, 15, 15, 15, 15, 16, 17, 14, 17, 16, 14, 16, 14, 14, 16, 15, 15, 16, 15, 15, 15, 17, 16, 15, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 228
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 227 200 [17, 18, 18, 15, 16, 15, 14, 15, 15, 16, 17, 16, 16, 15, 13, 16, 16, 18, 17, 16, 15, 17, 15, 16, 14, 16, 17, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 228
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 228 0 [13, 14, 15, 15, 16, 15, 16, 15, 17, 15, 16, 16, 16, 15, 15, 16, 17, 15, 17, 16, 16, 15, 15, 15, 16, 15, 15, 19, 16, 16, 16, 16, 16, 16, 15, 19, 17, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 228 40 [17, 16, 18, 19, 16, 15, 16, 15, 14, 15, 16, 17, 16, 17, 16, 17, 15, 15, 16, 16, 16, 16, 16, 16, 14, 16, 14, 16, 16, 16, 15, 15, 16, 16, 16, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 228 80 [14, 16, 16, 19, 17, 14, 16, 15, 15, 16, 16, 15, 15, 16, 16, 15, 15, 15, 15, 15, 15, 16, 18, 16, 15, 15, 15, 15, 15, 16, 14, 17, 15, 16, 17, 15, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 228 120 [16, 16, 17, 15, 14, 15, 16, 17, 15, 16, 18, 15, 17, 16, 14, 14, 16, 14, 15, 14, 18, 16, 15, 16, 17, 16, 15, 16, 17, 14, 16, 16, 15, 17, 16, 16, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 228 160 [15, 15, 15, 17, 16, 18, 15, 15, 17, 14, 15, 14, 15, 14, 14, 17, 17, 14, 14, 15, 14, 16, 14, 14, 17, 18, 16, 16, 17, 16, 16, 15, 16, 16, 15, 14, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 229
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 228 200 [15, 17, 15, 15, 17, 17, 16, 18, 16, 15, 20, 19, 17, 16, 17, 16, 15, 15, 14, 16, 17, 16, 16, 16, 16, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 229
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 229 0 [15, 14, 15, 17, 15, 16, 15, 16, 15, 16, 15, 17, 17, 15, 18, 16, 14, 15, 15, 16, 16, 16, 16, 16, 15, 14, 15, 14, 16, 15, 15, 15, 14, 16, 16, 15, 14, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 229 40 [15, 16, 14, 16, 17, 17, 16, 17, 16, 15, 14, 16, 17, 15, 16, 15, 16, 18, 16, 15, 16, 16, 15, 15, 15, 17, 15, 16, 15, 14, 17, 14, 16, 15, 16, 15, 16, 20, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 229 80 [17, 17, 15, 16, 15, 16, 17, 15, 17, 16, 15, 19, 16, 14, 17, 16, 15, 13, 15, 16, 15, 15, 15, 17, 17, 17, 16, 16, 16, 20, 20, 16, 15, 16, 14, 15, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 229 120 [16, 15, 16, 13, 15, 17, 16, 18, 15, 22, 17, 17, 15, 14, 15, 15, 17, 17, 14, 15, 16, 15, 17, 16, 18, 15, 15, 14, 15, 15, 17, 15, 15, 18, 15, 15, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 229 160 [15, 15, 15, 17, 15, 17, 15, 15, 15, 18, 16, 16, 18, 16, 15, 14, 17, 15, 17, 21, 16, 15, 13, 17, 15, 14, 17, 14, 18, 15, 17, 15, 17, 16, 16, 19, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 230
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 229 200 [15, 17, 14, 17, 15, 15, 15, 17, 14, 15, 15, 15, 14, 15, 17, 15, 16, 15, 16, 15, 14, 16, 14, 16, 15, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 230
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 230 0 [16, 17, 18, 15, 16, 15, 16, 17, 16, 15, 15, 16, 15, 16, 17, 18, 16, 19, 16, 15, 15, 16, 15, 17, 15, 16, 19, 16, 16, 15, 17, 14, 19, 18, 15, 16, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 230 40 [17, 16, 16, 16, 17, 17, 14, 17, 15, 18, 18, 17, 16, 15, 19, 18, 16, 16, 16, 16, 16, 16, 15, 16, 15, 16, 14, 16, 15, 17, 15, 14, 18, 14, 14, 15, 16, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 230 80 [15, 15, 13, 15, 16, 16, 15, 15, 15, 16, 14, 17, 15, 16, 16, 15, 15, 15, 16, 15, 18, 14, 15, 16, 15, 15, 16, 14, 15, 15, 15, 16, 16, 18, 14, 16, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 230 120 [17, 16, 17, 17, 15, 16, 18, 15, 17, 16, 15, 16, 15, 17, 15, 16, 17, 16, 15, 16, 16, 16, 15, 15, 17, 16, 15, 16, 14, 16, 15, 18, 14, 15, 16, 16, 14, 15, 22, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 230 160 [18, 16, 16, 16, 16, 17, 15, 15, 17, 16, 15, 16, 16, 16, 16, 15, 15, 17, 15, 19, 16, 18, 17, 19, 17, 16, 17, 16, 15, 16, 16, 18, 15, 15, 16, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 231
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 230 200 [16, 16, 14, 17, 14, 15, 15, 18, 13, 16, 14, 16, 16, 16, 17, 16, 17, 15, 16, 13, 16, 17, 16, 18, 16, 16, 18, 18, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 231
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 231 0 [17, 14, 17, 15, 17, 14, 17, 16, 16, 17, 17, 15, 15, 15, 15, 17, 15, 14, 16, 19, 16, 16, 16, 15, 15, 16, 15, 16, 14, 17, 17, 15, 15, 16, 15, 16, 15, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 231 40 [16, 16, 15, 19, 15, 15, 17, 16, 16, 16, 17, 15, 16, 15, 16, 17, 14, 16, 17, 15, 15, 16, 15, 17, 16, 16, 14, 15, 15, 16, 15, 15, 15, 14, 15, 15, 15, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 231 80 [16, 14, 15, 15, 15, 15, 15, 17, 16, 15, 13, 17, 17, 15, 14, 15, 20, 15, 14, 14, 16, 15, 14, 15, 16, 17, 16, 17, 14, 14, 17, 16, 15, 15, 17, 16, 15, 14, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 231 120 [17, 16, 18, 16, 16, 18, 15, 14, 15, 16, 15, 18, 16, 14, 15, 16, 14, 16, 15, 15, 17, 15, 17, 15, 15, 14, 15, 21, 16, 15, 16, 17, 16, 18, 14, 16, 17, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 231 160 [17, 15, 17, 14, 15, 17, 21, 14, 19, 14, 14, 17, 16, 16, 16, 15, 16, 18, 15, 15, 16, 16, 16, 18, 20, 15, 15, 16, 15, 15, 16, 16, 17, 15, 16, 17, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 232
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 231 200 [16, 17, 15, 17, 18, 15, 16, 17, 19, 16, 16, 14, 16, 16, 15, 15, 15, 15, 16, 15, 15, 14, 16, 15, 14, 16, 15, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 232
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 232 0 [16, 16, 15, 14, 17, 15, 16, 15, 15, 15, 16, 15, 16, 17, 14, 16, 18, 15, 14, 15, 15, 16, 18, 16, 16, 16, 16, 15, 14, 17, 15, 17, 15, 15, 15, 15, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 232 40 [15, 17, 16, 16, 14, 16, 16, 14, 19, 16, 15, 16, 15, 17, 17, 15, 15, 20, 15, 16, 16, 16, 19, 16, 15, 14, 18, 15, 15, 16, 14, 15, 14, 16, 18, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 232 80 [16, 15, 17, 16, 18, 15, 16, 14, 14, 15, 16, 18, 17, 14, 17, 19, 16, 18, 17, 16, 14, 14, 15, 19, 15, 15, 15, 17, 15, 19, 15, 16, 17, 14, 15, 16, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 232 120 [15, 15, 16, 16, 15, 16, 15, 14, 15, 18, 15, 14, 14, 17, 16, 18, 15, 17, 14, 14, 16, 16, 15, 15, 16, 17, 16, 16, 17, 18, 16, 15, 15, 17, 17, 17, 14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 232 160 [17, 15, 16, 17, 17, 17, 14, 15, 17, 15, 16, 18, 17, 17, 16, 15, 14, 14, 15, 15, 19, 17, 19, 14, 17, 16, 16, 15, 15, 14, 15, 19, 14, 14, 17, 15, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 233
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 232 200 [16, 17, 17, 18, 16, 15, 16, 15, 15, 16, 17, 16, 15, 16, 15, 17, 16, 16, 15, 14, 17, 16, 16, 16, 15, 15, 19, 14, 15, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 233
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 233 0 [15, 16, 15, 15, 16, 16, 17, 16, 14, 16, 17, 17, 15, 14, 19, 15, 17, 15, 15, 17, 15, 15, 16, 17, 16, 16, 16, 21, 16, 16, 17, 16, 15, 15, 18, 16, 16, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 233 40 [15, 16, 16, 15, 16, 16, 15, 15, 15, 15, 15, 16, 16, 15, 15, 14, 16, 14, 16, 18, 16, 16, 16, 16, 15, 15, 17, 14, 14, 14, 16, 16, 17, 16, 16, 15, 14, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 233 80 [15, 16, 18, 19, 17, 17, 15, 16, 16, 16, 18, 18, 18, 17, 18, 16, 15, 15, 17, 15, 18, 16, 15, 16, 15, 15, 15, 16, 15, 17, 16, 17, 16, 15, 16, 15, 17, 15, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 233 120 [19, 15, 16, 16, 15, 15, 16, 15, 14, 14, 15, 15, 16, 17, 17, 14, 16, 15, 16, 18, 15, 16, 15, 17, 16, 15, 16, 16, 15, 18, 16, 15, 16, 18, 18, 16, 16, 17, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 233 160 [15, 15, 16, 17, 16, 16, 16, 15, 16, 16, 15, 16, 17, 15, 15, 15, 15, 17, 17, 19, 17, 15, 16, 14, 18, 19, 17, 16, 15, 13, 14, 14, 15, 17, 16, 15, 14, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 234
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 233 200 [15, 17, 17, 17, 19, 16, 14, 15, 14, 15, 16, 16, 16, 19, 18, 18, 18, 14, 17, 14, 17, 19, 15, 16, 17, 16, 15, 17, 14, 16, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 234
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 234 0 [15, 16, 17, 16, 15, 13, 15, 15, 15, 15, 16, 17, 16, 15, 15, 16, 16, 15, 15, 16, 17, 16, 16, 15, 17, 15, 18, 16, 18, 15, 19, 16, 15, 17, 15, 16, 16, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 234 40 [16, 16, 15, 18, 16, 15, 16, 14, 15, 16, 18, 16, 16, 15, 14, 15, 16, 15, 15, 17, 17, 16, 16, 15, 17, 16, 13, 16, 13, 14, 16, 16, 15, 15, 15, 14, 16, 18, 16, 22] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 234 80 [15, 15, 17, 15, 15, 16, 15, 16, 16, 16, 15, 16, 15, 18, 16, 16, 15, 21, 16, 14, 15, 16, 18, 19, 16, 16, 15, 15, 17, 15, 15, 15, 14, 17, 17, 18, 17, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 234 120 [18, 16, 15, 15, 15, 17, 17, 17, 15, 15, 15, 16, 15, 18, 16, 17, 15, 21, 15, 15, 16, 16, 15, 15, 15, 17, 17, 14, 17, 15, 16, 16, 16, 16, 15, 14, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 234 160 [15, 15, 17, 17, 16, 14, 19, 18, 14, 15, 16, 15, 16, 15, 15, 15, 15, 17, 14, 17, 15, 15, 16, 16, 15, 15, 18, 17, 16, 18, 15, 15, 18, 16, 14, 17, 14, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 235
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 234 200 [17, 17, 15, 14, 14, 14, 14, 16, 16, 18, 16, 15, 15, 19, 17, 16, 14, 17, 17, 16, 17, 15, 14, 17, 17, 16, 17, 16, 15, 16, 14, 16, 14, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 235
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 235 0 [16, 17, 17, 15, 16, 15, 16, 16, 16, 17, 16, 14, 14, 15, 16, 15, 15, 19, 14, 15, 16, 17, 14, 14, 17, 16, 17, 14, 16, 18, 17, 14, 15, 15, 15, 15, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 235 40 [16, 17, 16, 15, 17, 14, 16, 15, 20, 17, 15, 15, 15, 18, 15, 17, 18, 14, 16, 17, 17, 15, 16, 16, 14, 15, 16, 16, 15, 18, 16, 16, 15, 15, 15, 14, 14, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 235 80 [15, 16, 15, 14, 15, 16, 15, 16, 15, 14, 15, 16, 14, 15, 14, 18, 15, 16, 17, 18, 15, 15, 16, 15, 16, 18, 14, 16, 17, 15, 14, 16, 16, 16, 15, 14, 18, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 235 120 [16, 15, 17, 17, 15, 16, 14, 16, 18, 16, 16, 18, 16, 16, 16, 16, 16, 15, 13, 15, 16, 14, 15, 15, 14, 16, 15, 16, 15, 14, 14, 15, 15, 15, 15, 15, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 235 160 [18, 13, 15, 15, 15, 15, 14, 16, 15, 16, 19, 15, 17, 17, 16, 16, 17, 15, 15, 15, 17, 16, 15, 17, 16, 17, 16, 17, 16, 16, 15, 18, 15, 16, 15, 14, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 236
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 235 200 [18, 15, 14, 15, 16, 15, 18, 17, 17, 15, 17, 15, 16, 16, 14, 15, 14, 14, 16, 15, 15, 16, 15, 15, 18, 15, 18, 17, 14, 16, 16, 15, 17, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
