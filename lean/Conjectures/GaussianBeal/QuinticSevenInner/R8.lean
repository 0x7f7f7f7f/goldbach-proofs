import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL8 : List Nat := [253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268]

set_option maxHeartbeats 0 in
theorem rowsOK8 : ∀ t ∈ rowsL8, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 253
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 253 0 [18, 16, 16, 15, 15, 18, 19, 17, 17, 15, 18, 15, 15, 16, 15, 16, 15, 15, 15, 14, 15, 15, 15, 15, 16, 15, 17, 18, 14, 16, 14, 17, 15, 15, 15, 16, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 253 40 [14, 17, 19, 14, 15, 17, 16, 17, 16, 16, 15, 15, 15, 16, 14, 16, 15, 16, 16, 16, 17, 16, 19, 17, 15, 15, 18, 15, 18, 17, 14, 15, 14, 16, 16, 16, 17, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 253 80 [14, 17, 14, 15, 17, 19, 19, 15, 17, 17, 15, 14, 15, 15, 15, 17, 16, 18, 15, 20, 15, 16, 16, 15, 16, 15, 17, 14, 17, 16, 14, 14, 17, 16, 21, 17, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 253 120 [16, 15, 15, 15, 15, 17, 16, 17, 15, 16, 17, 15, 16, 15, 18, 14, 15, 20, 16, 18, 14, 14, 17, 16, 15, 15, 16, 18, 16, 16, 16, 16, 16, 15, 15, 15, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 253 160 [18, 17, 15, 16, 14, 16, 17, 17, 15, 16, 17, 16, 14, 17, 16, 18, 20, 16, 19, 15, 15, 16, 15, 16, 23, 18, 15, 16, 17, 17, 14, 15, 17, 16, 14, 14, 17, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 253 200 [17, 15, 15, 17, 15, 17, 18, 15, 17, 17, 16, 16, 15, 13, 14, 15, 15, 16, 15, 16, 16, 16, 15, 15, 16, 15, 14, 16, 14, 17, 14, 16, 15, 16, 16, 17, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 254
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 253 240 [17, 14, 18, 16, 16, 17, 16, 16, 15, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 254
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 254 0 [16, 14, 17, 17, 16, 14, 16, 16, 15, 15, 16, 15, 15, 15, 15, 15, 17, 15, 14, 14, 16, 16, 14, 17, 14, 16, 16, 17, 15, 16, 17, 14, 16, 17, 17, 17, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 254 40 [17, 15, 16, 17, 16, 16, 15, 16, 15, 17, 17, 19, 17, 16, 14, 16, 14, 14, 19, 14, 18, 15, 17, 15, 17, 14, 15, 16, 14, 15, 17, 17, 15, 16, 17, 16, 18, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 254 80 [15, 15, 16, 15, 17, 16, 16, 18, 16, 16, 15, 16, 16, 14, 15, 16, 15, 15, 16, 13, 17, 16, 15, 17, 16, 17, 14, 15, 14, 16, 16, 17, 16, 16, 16, 17, 15, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 254 120 [15, 15, 15, 15, 17, 18, 14, 15, 16, 14, 15, 17, 16, 15, 16, 18, 17, 17, 16, 15, 22, 15, 17, 17, 15, 15, 15, 15, 16, 19, 15, 15, 15, 15, 15, 16, 18, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 254 160 [14, 16, 16, 15, 16, 16, 16, 16, 15, 14, 16, 16, 19, 16, 17, 14, 15, 15, 15, 15, 17, 17, 16, 14, 18, 16, 15, 14, 16, 17, 16, 15, 17, 17, 15, 15, 17, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 254 200 [15, 17, 16, 16, 17, 16, 18, 16, 16, 16, 16, 15, 15, 16, 17, 15, 15, 18, 16, 15, 16, 15, 14, 17, 16, 18, 17, 15, 18, 15, 14, 17, 15, 15, 14, 16, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 255
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 254 240 [14, 16, 15, 16, 15, 15, 17, 17, 14, 14, 16, 14, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 255
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 255 0 [17, 18, 16, 15, 16, 15, 15, 14, 16, 17, 17, 15, 16, 15, 17, 15, 16, 16, 14, 17, 17, 15, 17, 15, 18, 14, 16, 16, 15, 18, 18, 18, 17, 16, 17, 17, 16, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 255 40 [13, 16, 16, 15, 16, 17, 18, 15, 16, 16, 14, 16, 17, 15, 15, 16, 17, 16, 14, 15, 15, 16, 15, 18, 14, 16, 18, 14, 15, 14, 15, 14, 16, 16, 17, 19, 16, 14, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 255 80 [15, 14, 15, 17, 16, 19, 15, 17, 14, 15, 16, 17, 17, 16, 17, 17, 17, 14, 18, 14, 15, 16, 16, 17, 16, 16, 17, 15, 18, 15, 18, 15, 15, 17, 14, 16, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 255 120 [15, 16, 15, 16, 16, 16, 14, 14, 15, 15, 16, 16, 16, 15, 16, 16, 16, 14, 16, 19, 14, 15, 15, 20, 16, 15, 17, 16, 16, 17, 14, 17, 16, 17, 16, 14, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 255 160 [15, 22, 15, 16, 15, 16, 18, 16, 15, 20, 16, 16, 16, 15, 14, 15, 14, 14, 15, 15, 16, 15, 15, 16, 16, 14, 16, 15, 14, 14, 17, 17, 15, 16, 17, 15, 18, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 255 200 [18, 16, 17, 16, 15, 16, 14, 17, 15, 16, 15, 16, 17, 18, 16, 17, 17, 15, 15, 15, 16, 15, 15, 14, 18, 17, 16, 15, 16, 16, 16, 14, 16, 14, 15, 15, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 256
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 255 240 [16, 15, 17, 16, 14, 16, 17, 15, 16, 17, 14, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 256
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 256 0 [17, 16, 17, 15, 19, 17, 15, 17, 15, 15, 15, 15, 16, 17, 15, 15, 15, 15, 16, 17, 16, 15, 16, 18, 15, 14, 16, 14, 18, 15, 16, 15, 15, 16, 15, 16, 16, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 256 40 [15, 15, 14, 15, 14, 15, 15, 15, 18, 16, 17, 15, 15, 17, 14, 15, 17, 15, 15, 15, 16, 16, 17, 16, 16, 15, 17, 15, 19, 16, 15, 15, 16, 17, 21, 17, 16, 14, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 256 80 [16, 15, 17, 16, 15, 16, 16, 14, 20, 16, 15, 19, 15, 14, 16, 15, 16, 16, 16, 18, 18, 16, 16, 18, 17, 16, 15, 15, 14, 17, 18, 17, 16, 14, 15, 15, 15, 19, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 256 120 [17, 14, 16, 15, 15, 16, 16, 15, 16, 15, 15, 15, 18, 18, 16, 16, 19, 15, 17, 14, 17, 16, 16, 17, 17, 17, 16, 16, 16, 16, 17, 14, 16, 17, 18, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 256 160 [20, 16, 16, 17, 16, 16, 15, 16, 16, 15, 16, 15, 19, 17, 17, 16, 15, 15, 16, 14, 15, 16, 15, 15, 18, 15, 18, 16, 17, 15, 16, 16, 15, 15, 15, 16, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 256 200 [16, 15, 17, 15, 17, 17, 17, 16, 15, 16, 16, 16, 16, 16, 17, 15, 16, 15, 16, 16, 15, 16, 19, 16, 15, 16, 15, 17, 16, 18, 15, 16, 16, 15, 17, 16, 17, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 257
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 256 240 [15, 17, 14, 16, 14, 15, 18, 14, 15, 15, 17, 16, 18, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 257
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 257 0 [16, 16, 16, 16, 17, 14, 17, 15, 16, 15, 16, 15, 15, 15, 14, 18, 17, 15, 15, 15, 16, 16, 17, 15, 17, 15, 16, 15, 13, 15, 14, 19, 16, 19, 15, 15, 17, 19, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 257 40 [18, 16, 17, 18, 17, 16, 17, 15, 16, 15, 15, 16, 16, 15, 16, 16, 15, 16, 16, 18, 16, 15, 15, 16, 16, 17, 15, 16, 18, 16, 16, 15, 16, 17, 16, 14, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 257 80 [16, 16, 16, 17, 15, 15, 16, 17, 16, 15, 15, 16, 14, 19, 17, 17, 15, 16, 14, 15, 16, 16, 17, 15, 15, 15, 17, 17, 15, 15, 18, 18, 17, 16, 17, 15, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 257 120 [17, 15, 17, 16, 18, 17, 17, 15, 15, 16, 15, 18, 14, 17, 17, 16, 15, 15, 14, 16, 15, 15, 17, 16, 15, 14, 13, 17, 16, 16, 13, 15, 16, 14, 15, 15, 14, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 257 160 [16, 16, 17, 15, 15, 15, 17, 16, 16, 15, 14, 16, 15, 19, 16, 18, 17, 16, 14, 16, 17, 16, 17, 16, 15, 15, 17, 15, 16, 16, 17, 18, 17, 15, 16, 17, 14, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 257 200 [14, 16, 18, 16, 14, 15, 16, 14, 16, 15, 15, 14, 16, 15, 15, 16, 13, 16, 16, 19, 16, 18, 17, 15, 14, 17, 16, 15, 16, 17, 13, 16, 19, 15, 16, 15, 17, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 258
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 257 240 [17, 15, 15, 18, 16, 15, 16, 14, 15, 15, 16, 17, 16, 16, 17, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 258
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 258 0 [19, 15, 16, 16, 16, 14, 16, 16, 16, 16, 15, 19, 15, 19, 16, 17, 15, 15, 15, 16, 17, 16, 14, 15, 16, 15, 15, 16, 16, 17, 16, 15, 15, 18, 14, 16, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 258 40 [14, 18, 15, 17, 17, 16, 15, 16, 14, 15, 17, 15, 15, 15, 15, 15, 16, 16, 16, 16, 17, 16, 17, 16, 15, 16, 18, 15, 14, 16, 17, 15, 15, 16, 15, 18, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 258 80 [16, 15, 15, 14, 15, 16, 13, 15, 16, 15, 15, 18, 16, 17, 16, 15, 16, 14, 15, 16, 16, 14, 17, 16, 16, 17, 15, 16, 16, 15, 17, 18, 15, 15, 15, 16, 14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 258 120 [16, 17, 18, 16, 15, 17, 17, 15, 16, 16, 17, 18, 14, 17, 14, 15, 17, 16, 17, 16, 16, 16, 15, 15, 15, 16, 14, 16, 17, 15, 14, 17, 15, 16, 21, 15, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 258 160 [15, 14, 14, 16, 16, 17, 15, 15, 16, 16, 15, 16, 16, 14, 16, 14, 21, 18, 15, 16, 17, 15, 16, 15, 16, 14, 15, 15, 16, 15, 16, 16, 15, 14, 15, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 258 200 [16, 17, 14, 15, 14, 13, 18, 14, 18, 17, 16, 16, 17, 15, 14, 19, 15, 17, 17, 16, 18, 16, 16, 17, 15, 17, 15, 18, 14, 14, 16, 16, 16, 16, 14, 17, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 259
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 258 240 [16, 15, 15, 17, 16, 15, 18, 16, 16, 15, 14, 16, 16, 15, 14, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 259
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 259 0 [17, 16, 16, 17, 16, 16, 16, 16, 16, 16, 15, 17, 17, 15, 16, 16, 15, 15, 16, 13, 16, 19, 16, 16, 16, 17, 14, 17, 15, 16, 15, 15, 15, 15, 17, 14, 19, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 259 40 [15, 18, 15, 17, 14, 15, 17, 15, 16, 16, 15, 15, 17, 14, 16, 15, 17, 17, 16, 14, 15, 17, 17, 15, 17, 15, 17, 15, 15, 15, 14, 17, 14, 17, 17, 14, 16, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 259 80 [14, 17, 17, 18, 16, 15, 15, 18, 15, 14, 16, 15, 15, 15, 14, 13, 14, 14, 15, 15, 15, 15, 15, 17, 16, 15, 17, 19, 14, 19, 17, 15, 15, 16, 13, 16, 14, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 259 120 [17, 15, 19, 14, 18, 17, 15, 15, 17, 19, 14, 17, 15, 15, 19, 17, 15, 16, 15, 16, 15, 16, 17, 16, 16, 14, 14, 14, 15, 15, 16, 17, 16, 16, 17, 16, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 259 160 [14, 16, 16, 16, 14, 19, 16, 15, 17, 16, 16, 16, 15, 15, 16, 15, 16, 14, 17, 15, 18, 15, 14, 16, 14, 14, 16, 16, 17, 15, 15, 15, 15, 15, 15, 17, 17, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 259 200 [17, 16, 15, 17, 16, 15, 15, 14, 18, 14, 16, 16, 16, 16, 16, 16, 17, 15, 15, 14, 15, 16, 15, 17, 17, 16, 17, 15, 15, 17, 16, 15, 15, 14, 16, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 260
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 259 240 [15, 18, 15, 15, 15, 16, 15, 17, 17, 15, 15, 17, 15, 15, 16, 16, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 260
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 260 0 [14, 14, 14, 15, 16, 15, 17, 16, 16, 14, 15, 15, 15, 15, 16, 16, 18, 15, 16, 15, 15, 15, 15, 14, 18, 19, 14, 17, 15, 20, 15, 15, 16, 17, 14, 16, 15, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 260 40 [16, 15, 14, 16, 15, 18, 14, 14, 16, 15, 15, 15, 15, 18, 17, 15, 15, 17, 16, 18, 16, 13, 14, 14, 17, 17, 16, 16, 15, 16, 15, 17, 15, 15, 15, 15, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 260 80 [14, 17, 17, 17, 16, 18, 17, 16, 17, 15, 15, 16, 16, 17, 15, 15, 15, 16, 15, 16, 19, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 18, 18, 17, 14, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 260 120 [16, 17, 14, 15, 17, 15, 16, 16, 15, 17, 17, 15, 15, 17, 15, 18, 16, 16, 16, 14, 16, 14, 16, 16, 18, 15, 18, 15, 16, 15, 16, 16, 15, 16, 15, 16, 15, 14, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 260 160 [15, 18, 16, 17, 15, 18, 14, 17, 16, 14, 18, 15, 16, 16, 16, 19, 15, 15, 15, 15, 15, 16, 16, 15, 15, 16, 16, 15, 16, 14, 17, 16, 15, 14, 15, 15, 17, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 260 200 [15, 19, 14, 15, 15, 16, 15, 15, 16, 18, 15, 16, 17, 15, 21, 19, 16, 15, 17, 15, 16, 15, 16, 16, 15, 16, 14, 15, 16, 15, 17, 16, 16, 15, 16, 14, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 261
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 260 240 [16, 13, 18, 15, 13, 14, 18, 15, 14, 14, 17, 15, 16, 15, 17, 15, 16, 17, 15, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 261
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 261 0 [21, 15, 17, 16, 15, 15, 15, 16, 20, 16, 16, 15, 14, 16, 15, 14, 15, 16, 16, 19, 17, 17, 15, 16, 15, 15, 16, 16, 15, 16, 15, 19, 15, 15, 16, 15, 16, 19, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 261 40 [16, 16, 17, 14, 16, 15, 16, 15, 15, 14, 15, 15, 16, 15, 18, 15, 15, 18, 16, 14, 16, 16, 15, 15, 15, 14, 17, 15, 18, 14, 18, 17, 16, 15, 16, 16, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 261 80 [15, 15, 16, 16, 16, 14, 16, 19, 17, 14, 15, 15, 14, 15, 15, 17, 16, 17, 16, 15, 17, 15, 14, 16, 15, 17, 14, 14, 16, 16, 14, 15, 16, 16, 15, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 261 120 [15, 15, 15, 17, 14, 15, 14, 16, 13, 15, 14, 15, 15, 16, 13, 15, 21, 14, 15, 16, 15, 16, 14, 15, 15, 16, 15, 16, 16, 17, 15, 17, 14, 14, 17, 17, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 261 160 [14, 16, 16, 15, 20, 16, 15, 16, 15, 18, 15, 15, 14, 17, 15, 15, 15, 18, 15, 16, 14, 17, 16, 19, 18, 15, 14, 16, 16, 14, 15, 15, 16, 16, 15, 14, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 261 200 [19, 16, 16, 15, 16, 19, 16, 16, 16, 19, 16, 16, 17, 15, 18, 17, 14, 16, 17, 16, 18, 17, 16, 15, 15, 16, 16, 16, 16, 15, 16, 15, 14, 15, 16, 17, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 262
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 261 240 [16, 14, 17, 15, 14, 15, 17, 14, 16, 17, 15, 16, 15, 16, 16, 17, 13, 16, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 262
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 262 0 [16, 14, 18, 16, 15, 17, 17, 16, 17, 14, 16, 18, 16, 16, 15, 19, 16, 15, 18, 15, 17, 15, 15, 15, 15, 15, 15, 16, 17, 16, 15, 15, 15, 16, 16, 17, 15, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 262 40 [17, 15, 13, 17, 14, 17, 15, 14, 16, 17, 15, 14, 16, 16, 15, 18, 14, 15, 17, 16, 15, 16, 15, 14, 16, 15, 16, 16, 14, 15, 15, 16, 15, 17, 16, 16, 18, 18, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 262 80 [14, 13, 16, 13, 16, 16, 17, 18, 14, 16, 17, 20, 16, 14, 18, 16, 15, 17, 16, 16, 15, 18, 16, 20, 15, 16, 14, 15, 19, 15, 16, 15, 15, 15, 16, 16, 17, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 262 120 [15, 16, 16, 15, 15, 15, 14, 15, 15, 15, 15, 15, 17, 14, 15, 15, 15, 17, 16, 17, 16, 14, 18, 17, 15, 17, 16, 15, 15, 14, 15, 15, 18, 16, 16, 17, 13, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 262 160 [16, 14, 16, 16, 15, 15, 17, 17, 16, 15, 16, 15, 16, 17, 14, 14, 17, 17, 15, 16, 16, 18, 15, 16, 16, 15, 15, 18, 17, 17, 15, 17, 14, 15, 15, 15, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 262 200 [14, 17, 14, 16, 17, 14, 15, 16, 17, 15, 14, 15, 17, 14, 16, 15, 15, 16, 17, 17, 17, 16, 15, 17, 15, 15, 17, 16, 16, 17, 15, 17, 15, 15, 16, 14, 15, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 263
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 262 240 [15, 17, 15, 15, 17, 16, 15, 16, 15, 15, 15, 15, 18, 16, 16, 15, 15, 16, 16, 18, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 263
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 263 0 [16, 15, 16, 16, 16, 16, 16, 16, 15, 15, 15, 15, 16, 15, 16, 15, 15, 17, 15, 16, 17, 14, 17, 15, 17, 15, 18, 15, 15, 16, 15, 18, 15, 15, 16, 17, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 263 40 [15, 18, 16, 15, 17, 15, 14, 15, 18, 18, 18, 17, 15, 15, 15, 16, 21, 16, 16, 16, 16, 15, 17, 16, 16, 16, 15, 18, 15, 19, 18, 15, 16, 15, 16, 16, 14, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 263 80 [13, 16, 16, 21, 15, 17, 15, 18, 15, 15, 14, 16, 14, 14, 16, 14, 15, 15, 16, 16, 18, 15, 15, 13, 15, 16, 15, 16, 16, 16, 15, 16, 14, 17, 16, 18, 16, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 263 120 [15, 18, 15, 17, 15, 17, 15, 17, 15, 17, 17, 14, 16, 17, 15, 15, 19, 14, 16, 16, 15, 16, 15, 17, 15, 16, 18, 15, 18, 16, 15, 17, 15, 15, 17, 14, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 263 160 [18, 18, 16, 16, 15, 15, 17, 15, 17, 16, 16, 16, 19, 16, 16, 18, 16, 15, 19, 15, 15, 16, 15, 15, 15, 18, 17, 18, 16, 16, 16, 19, 15, 16, 17, 17, 18, 17, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 263 200 [18, 15, 14, 17, 18, 16, 16, 16, 14, 16, 16, 16, 15, 15, 16, 15, 18, 15, 16, 14, 15, 14, 15, 15, 16, 16, 17, 16, 16, 18, 14, 16, 15, 16, 15, 15, 15, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 264
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 263 240 [17, 17, 18, 19, 15, 16, 15, 16, 17, 17, 16, 16, 15, 15, 15, 14, 16, 18, 15, 15, 15, 18, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 264
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 264 0 [18, 19, 15, 16, 19, 15, 17, 14, 14, 18, 15, 18, 18, 15, 16, 16, 16, 14, 14, 16, 17, 14, 17, 16, 17, 17, 15, 16, 18, 14, 15, 15, 15, 17, 16, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 264 40 [15, 15, 17, 15, 14, 15, 16, 17, 21, 15, 18, 15, 18, 15, 18, 16, 16, 17, 16, 15, 16, 16, 15, 18, 15, 16, 18, 15, 19, 19, 18, 15, 18, 16, 16, 17, 18, 18, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 264 80 [15, 16, 15, 16, 16, 16, 15, 14, 16, 15, 17, 15, 14, 19, 16, 16, 17, 15, 17, 15, 17, 16, 16, 17, 17, 17, 18, 18, 17, 15, 16, 15, 16, 16, 14, 18, 17, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 264 120 [15, 17, 14, 18, 15, 17, 15, 16, 16, 19, 14, 16, 16, 16, 16, 15, 15, 15, 16, 14, 16, 16, 15, 16, 15, 16, 14, 15, 15, 16, 15, 14, 14, 14, 16, 16, 15, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 264 160 [15, 16, 15, 13, 16, 16, 15, 18, 18, 16, 15, 15, 16, 15, 16, 15, 16, 16, 15, 16, 17, 14, 15, 15, 15, 15, 15, 16, 16, 16, 14, 16, 17, 17, 16, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 264 200 [15, 16, 17, 15, 15, 16, 15, 15, 16, 15, 15, 17, 15, 14, 14, 16, 17, 14, 16, 15, 15, 15, 16, 14, 13, 20, 21, 14, 15, 16, 16, 15, 16, 17, 18, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 265
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 264 240 [16, 16, 16, 19, 19, 16, 14, 16, 16, 16, 18, 15, 14, 16, 17, 15, 17, 17, 16, 16, 17, 15, 19, 21, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 265
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 265 0 [15, 14, 16, 15, 16, 18, 15, 16, 16, 15, 15, 15, 15, 15, 15, 17, 16, 16, 17, 15, 15, 17, 15, 16, 15, 15, 16, 17, 17, 14, 15, 16, 17, 16, 16, 16, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 265 40 [16, 15, 16, 16, 15, 16, 20, 14, 14, 15, 19, 18, 15, 17, 15, 15, 16, 15, 15, 15, 15, 16, 15, 15, 15, 17, 16, 15, 18, 19, 15, 17, 16, 16, 18, 16, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 265 80 [17, 14, 15, 17, 18, 15, 15, 16, 18, 16, 14, 15, 15, 16, 16, 17, 17, 18, 14, 16, 17, 16, 15, 16, 17, 15, 15, 16, 15, 15, 15, 15, 19, 16, 15, 14, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 265 120 [18, 18, 15, 16, 16, 15, 16, 15, 17, 15, 18, 16, 19, 15, 16, 16, 15, 17, 16, 17, 15, 16, 16, 14, 16, 15, 15, 15, 16, 19, 17, 13, 19, 17, 14, 16, 18, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 265 160 [18, 16, 16, 16, 16, 15, 17, 18, 15, 15, 16, 17, 17, 16, 15, 15, 18, 15, 14, 15, 14, 17, 18, 17, 16, 15, 17, 16, 16, 16, 15, 16, 15, 17, 17, 15, 15, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 265 200 [15, 15, 15, 15, 15, 15, 16, 16, 15, 17, 15, 17, 16, 17, 16, 15, 20, 16, 16, 18, 16, 16, 17, 17, 16, 15, 15, 17, 17, 17, 15, 16, 17, 18, 17, 15, 15, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 266
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 265 240 [16, 15, 15, 16, 17, 16, 16, 16, 15, 18, 16, 15, 16, 15, 15, 16, 17, 15, 14, 15, 15, 18, 16, 14, 17, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 266
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 266 0 [17, 15, 14, 15, 15, 14, 18, 16, 17, 15, 17, 16, 14, 16, 15, 16, 16, 16, 14, 17, 15, 14, 15, 16, 15, 17, 16, 16, 16, 17, 20, 16, 19, 15, 18, 15, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 266 40 [16, 16, 17, 13, 19, 15, 15, 18, 16, 15, 18, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 17, 15, 15, 15, 16, 13, 14, 16, 17, 16, 16, 16, 16, 17, 17, 18, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 266 80 [16, 17, 14, 14, 18, 16, 16, 17, 17, 16, 16, 15, 16, 15, 16, 17, 17, 15, 16, 16, 15, 16, 16, 16, 17, 16, 16, 16, 14, 24, 15, 15, 16, 14, 16, 17, 15, 14, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 266 120 [15, 14, 17, 17, 20, 16, 15, 16, 14, 15, 17, 15, 14, 15, 14, 17, 15, 15, 15, 15, 15, 15, 16, 15, 20, 17, 16, 15, 15, 18, 16, 20, 17, 16, 15, 16, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 266 160 [17, 15, 16, 16, 15, 15, 15, 17, 15, 16, 15, 16, 16, 16, 14, 17, 16, 15, 14, 16, 17, 17, 14, 15, 15, 16, 16, 17, 15, 15, 15, 15, 14, 20, 15, 14, 17, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 266 200 [16, 14, 15, 16, 16, 19, 19, 16, 15, 18, 18, 17, 17, 18, 16, 16, 16, 18, 16, 15, 16, 20, 17, 15, 18, 17, 16, 15, 17, 16, 14, 17, 16, 15, 17, 14, 16, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 267
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 266 240 [15, 15, 14, 18, 16, 15, 14, 18, 15, 16, 15, 17, 19, 18, 17, 15, 15, 14, 15, 15, 15, 16, 16, 18, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 267
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 267 0 [18, 14, 16, 14, 15, 16, 17, 14, 14, 16, 14, 15, 16, 14, 18, 15, 15, 15, 16, 15, 16, 17, 16, 16, 16, 15, 15, 17, 16, 16, 17, 17, 15, 15, 18, 20, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 267 40 [16, 16, 16, 16, 14, 17, 15, 16, 16, 16, 16, 14, 15, 14, 15, 16, 16, 15, 16, 14, 14, 16, 15, 16, 18, 16, 15, 16, 16, 15, 15, 18, 15, 16, 16, 17, 14, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 267 80 [14, 17, 18, 17, 18, 16, 14, 23, 16, 22, 16, 16, 16, 16, 13, 15, 16, 14, 17, 16, 16, 17, 16, 15, 15, 16, 16, 15, 15, 15, 16, 15, 16, 17, 14, 18, 19, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 267 120 [14, 15, 17, 15, 14, 17, 16, 17, 19, 15, 14, 17, 15, 14, 17, 15, 15, 15, 16, 16, 17, 15, 17, 16, 15, 16, 16, 15, 15, 16, 15, 16, 15, 18, 18, 15, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 267 160 [15, 15, 15, 15, 14, 16, 16, 17, 17, 15, 15, 18, 16, 16, 15, 16, 15, 18, 15, 16, 16, 15, 18, 17, 17, 18, 15, 18, 17, 16, 15, 16, 15, 15, 17, 17, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 267 200 [15, 14, 15, 16, 15, 15, 19, 15, 14, 15, 16, 14, 16, 15, 19, 18, 15, 17, 16, 14, 16, 17, 16, 17, 15, 14, 16, 17, 15, 15, 15, 15, 16, 16, 17, 17, 20, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 268
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 267 240 [16, 16, 15, 16, 18, 15, 14, 16, 16, 15, 16, 16, 15, 17, 15, 14, 21, 16, 16, 15, 16, 15, 15, 15, 15, 16, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 268
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 268 0 [16, 18, 15, 19, 16, 20, 18, 16, 16, 15, 17, 16, 15, 16, 15, 16, 15, 16, 17, 15, 16, 15, 18, 19, 14, 16, 16, 15, 15, 17, 17, 14, 17, 15, 15, 19, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 268 40 [15, 17, 16, 15, 15, 22, 14, 15, 16, 15, 16, 15, 16, 15, 15, 15, 17, 14, 15, 17, 16, 14, 16, 18, 15, 16, 16, 16, 18, 14, 16, 17, 16, 15, 14, 19, 18, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 268 80 [16, 15, 16, 16, 15, 18, 15, 15, 17, 17, 15, 16, 13, 16, 15, 15, 21, 18, 15, 17, 15, 16, 15, 17, 16, 15, 15, 16, 15, 16, 17, 17, 15, 15, 17, 15, 17, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 268 120 [16, 16, 16, 15, 15, 16, 15, 18, 16, 17, 14, 14, 17, 16, 16, 15, 15, 15, 17, 15, 16, 14, 18, 14, 15, 15, 16, 17, 14, 15, 18, 15, 13, 15, 18, 16, 16, 15, 13, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 268 160 [16, 20, 14, 15, 15, 15, 17, 16, 16, 15, 14, 15, 17, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 15, 17, 18, 15, 17, 17, 15, 16, 15, 17, 19, 18, 15, 14, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 268 200 [15, 16, 15, 18, 16, 16, 16, 16, 14, 19, 14, 16, 15, 18, 16, 14, 17, 17, 15, 13, 16, 17, 16, 15, 18, 15, 17, 17, 16, 17, 18, 15, 18, 17, 16, 15, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 269
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 268 240 [16, 15, 18, 16, 14, 15, 16, 16, 16, 18, 17, 15, 15, 16, 16, 15, 16, 18, 16, 15, 17, 15, 17, 17, 16, 16, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
