import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL14 : List Nat := [338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349]

set_option maxHeartbeats 0 in
theorem rowsOK14 : ∀ t ∈ rowsL14, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 338
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 338 0 [15, 15, 15, 16, 14, 14, 15, 15, 15, 15, 14, 18, 17, 14, 15, 14, 16, 15, 15, 14, 16, 16, 18, 17, 16, 16, 15, 16, 18, 16, 15, 18, 16, 17, 15, 17, 18, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 338 40 [15, 16, 15, 17, 15, 15, 16, 15, 15, 18, 15, 15, 14, 14, 16, 15, 18, 14, 16, 15, 16, 15, 14, 15, 16, 14, 15, 17, 15, 16, 14, 15, 16, 16, 14, 16, 17, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 338 80 [14, 16, 16, 19, 15, 16, 19, 16, 16, 18, 15, 15, 17, 15, 17, 15, 17, 14, 16, 14, 16, 17, 16, 15, 16, 16, 17, 20, 15, 15, 16, 15, 15, 16, 14, 17, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 338 120 [16, 16, 16, 15, 16, 14, 15, 16, 16, 15, 14, 16, 16, 16, 15, 17, 16, 20, 16, 17, 17, 14, 15, 15, 15, 15, 16, 16, 16, 18, 15, 16, 15, 18, 15, 16, 15, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 338 160 [17, 15, 15, 15, 16, 16, 15, 15, 17, 15, 16, 16, 16, 21, 15, 17, 15, 16, 15, 15, 15, 15, 16, 16, 14, 16, 15, 14, 16, 16, 14, 14, 14, 15, 16, 17, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 338 200 [15, 15, 15, 15, 17, 14, 18, 18, 17, 17, 19, 17, 16, 15, 15, 16, 18, 17, 16, 15, 19, 17, 17, 17, 16, 16, 18, 16, 20, 16, 15, 14, 19, 17, 15, 14, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 338 240 [16, 15, 16, 17, 17, 16, 16, 16, 18, 15, 17, 14, 19, 14, 16, 16, 18, 16, 14, 15, 17, 15, 15, 15, 17, 15, 16, 16, 15, 16, 15, 17, 16, 16, 15, 14, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 338 280 [17, 15, 21, 18, 16, 16, 14, 17, 15, 17, 15, 15, 16, 18, 15, 14, 16, 15, 14, 16, 16, 18, 16, 16, 15, 16, 17, 15, 16, 15, 17, 17, 16, 14, 14, 15, 19, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 339
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 338 320 [16, 15, 15, 18, 14, 19, 14, 16, 17, 18, 15, 16, 17, 16, 16, 15, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 339
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 339 0 [17, 15, 15, 14, 17, 16, 14, 16, 15, 15, 19, 16, 14, 16, 18, 14, 16, 16, 18, 14, 16, 16, 18, 18, 17, 15, 14, 14, 15, 16, 16, 17, 14, 16, 15, 16, 15, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 339 40 [19, 14, 16, 15, 18, 17, 16, 18, 16, 15, 17, 16, 16, 15, 16, 17, 17, 17, 15, 14, 15, 15, 16, 14, 16, 14, 17, 16, 16, 15, 15, 16, 16, 16, 15, 15, 15, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 339 80 [17, 15, 18, 16, 17, 13, 15, 16, 16, 16, 16, 16, 17, 16, 14, 15, 15, 15, 17, 19, 17, 17, 16, 15, 14, 16, 15, 16, 15, 15, 14, 16, 16, 15, 15, 17, 15, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 339 120 [14, 15, 17, 15, 16, 14, 15, 15, 15, 14, 14, 15, 16, 15, 18, 15, 19, 15, 17, 18, 15, 18, 17, 18, 15, 15, 14, 14, 19, 19, 15, 17, 15, 16, 16, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 339 160 [17, 17, 18, 16, 14, 16, 17, 15, 17, 17, 17, 17, 18, 17, 15, 16, 15, 18, 15, 15, 15, 15, 15, 15, 14, 16, 15, 15, 19, 17, 16, 15, 17, 17, 15, 15, 16, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 339 200 [16, 15, 15, 16, 16, 17, 16, 15, 15, 15, 14, 17, 17, 16, 16, 17, 17, 14, 16, 16, 16, 17, 16, 16, 15, 17, 16, 17, 16, 16, 17, 17, 15, 15, 15, 15, 18, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 339 240 [14, 15, 16, 14, 15, 20, 16, 15, 15, 17, 15, 15, 15, 15, 17, 16, 15, 15, 15, 16, 15, 19, 17, 16, 16, 17, 15, 16, 15, 15, 15, 14, 20, 15, 17, 18, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 339 280 [15, 15, 17, 16, 17, 16, 16, 17, 17, 15, 18, 16, 16, 15, 16, 16, 14, 14, 16, 17, 17, 14, 15, 15, 15, 15, 16, 15, 16, 15, 17, 15, 16, 16, 15, 16, 15, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 340
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 339 320 [14, 16, 16, 14, 15, 15, 15, 16, 15, 15, 15, 18, 16, 19, 16, 17, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 340
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 340 0 [16, 15, 20, 16, 18, 18, 17, 15, 16, 16, 16, 20, 17, 16, 15, 14, 17, 16, 17, 16, 14, 15, 15, 15, 17, 15, 15, 16, 17, 15, 17, 16, 16, 15, 16, 15, 15, 16, 15, 22] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 340 40 [17, 17, 15, 15, 17, 14, 14, 15, 16, 16, 16, 18, 19, 17, 16, 17, 15, 22, 16, 15, 15, 14, 16, 15, 16, 17, 16, 15, 15, 15, 17, 19, 15, 17, 16, 15, 15, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 340 80 [18, 16, 16, 16, 17, 15, 15, 14, 15, 15, 16, 15, 14, 17, 17, 16, 15, 14, 15, 16, 15, 17, 16, 18, 14, 17, 15, 14, 15, 16, 18, 17, 17, 16, 16, 15, 16, 15, 22, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 340 120 [17, 17, 13, 15, 15, 14, 16, 19, 18, 15, 15, 16, 16, 15, 15, 15, 15, 15, 16, 16, 14, 15, 14, 16, 16, 16, 14, 15, 14, 19, 15, 18, 14, 16, 16, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 340 160 [15, 16, 17, 16, 21, 14, 18, 15, 16, 16, 16, 15, 16, 18, 15, 16, 14, 16, 17, 16, 16, 17, 16, 15, 17, 16, 14, 16, 15, 17, 17, 15, 15, 15, 16, 18, 15, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 340 200 [16, 15, 16, 15, 15, 15, 15, 15, 15, 14, 19, 19, 17, 15, 16, 15, 16, 18, 14, 14, 17, 15, 17, 17, 15, 17, 16, 16, 15, 18, 16, 16, 15, 15, 18, 16, 21, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 340 240 [16, 15, 19, 15, 14, 16, 15, 16, 17, 15, 19, 13, 16, 14, 17, 16, 16, 16, 17, 16, 15, 15, 15, 17, 16, 19, 17, 16, 15, 15, 13, 16, 15, 16, 16, 16, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 340 280 [16, 15, 14, 16, 17, 17, 17, 15, 18, 17, 15, 17, 16, 17, 16, 16, 17, 15, 17, 16, 15, 18, 15, 17, 15, 15, 16, 16, 14, 17, 15, 16, 15, 15, 16, 16, 18, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 341
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 340 320 [16, 14, 16, 14, 18, 19, 16, 16, 16, 16, 16, 15, 16, 17, 16, 16, 15, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 341
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 341 0 [16, 15, 16, 15, 16, 15, 15, 18, 16, 16, 14, 15, 16, 15, 14, 15, 16, 19, 16, 15, 16, 16, 16, 16, 15, 16, 14, 16, 16, 17, 14, 15, 16, 15, 15, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 341 40 [15, 15, 18, 17, 18, 16, 14, 16, 15, 17, 16, 16, 15, 18, 17, 16, 15, 16, 16, 16, 16, 16, 16, 16, 15, 16, 14, 18, 15, 16, 16, 15, 15, 18, 15, 17, 16, 15, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 341 80 [16, 17, 15, 17, 16, 16, 17, 14, 17, 16, 20, 16, 16, 15, 16, 15, 15, 17, 14, 14, 15, 15, 16, 18, 15, 15, 17, 14, 15, 17, 15, 14, 16, 16, 16, 15, 17, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 341 120 [16, 16, 16, 16, 17, 15, 14, 14, 17, 17, 15, 17, 16, 14, 17, 15, 15, 17, 16, 16, 16, 16, 17, 15, 16, 15, 14, 16, 14, 17, 17, 16, 14, 16, 15, 15, 16, 14, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 341 160 [15, 14, 16, 15, 15, 17, 16, 21, 15, 15, 17, 15, 15, 16, 17, 15, 17, 17, 15, 16, 14, 18, 16, 17, 16, 17, 15, 14, 20, 16, 15, 15, 18, 18, 14, 21, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 341 200 [17, 15, 15, 16, 16, 15, 15, 15, 16, 14, 15, 17, 16, 16, 17, 14, 16, 15, 16, 17, 13, 15, 16, 15, 16, 15, 17, 17, 16, 21, 16, 16, 17, 17, 16, 17, 16, 15, 22, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 341 240 [15, 14, 16, 15, 17, 17, 15, 14, 14, 16, 16, 16, 15, 17, 17, 14, 18, 16, 14, 15, 19, 17, 15, 15, 15, 17, 16, 15, 14, 15, 15, 16, 15, 17, 16, 15, 16, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 341 280 [14, 14, 17, 15, 15, 16, 16, 19, 16, 17, 16, 15, 15, 16, 18, 15, 16, 15, 15, 16, 16, 17, 19, 15, 16, 17, 17, 16, 16, 15, 16, 14, 17, 18, 15, 17, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 342
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 341 320 [15, 15, 15, 14, 14, 15, 18, 15, 15, 15, 15, 16, 14, 16, 16, 16, 16, 15, 17, 15, 15, 25] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 342
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 342 0 [14, 17, 18, 17, 14, 18, 15, 16, 15, 16, 15, 16, 16, 16, 16, 15, 16, 19, 16, 17, 16, 16, 15, 16, 14, 16, 15, 15, 17, 15, 15, 14, 16, 17, 18, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 342 40 [16, 18, 16, 16, 15, 14, 16, 15, 18, 19, 17, 16, 18, 18, 15, 15, 17, 15, 15, 16, 15, 16, 16, 16, 15, 17, 18, 15, 16, 17, 15, 15, 16, 18, 15, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 342 80 [15, 16, 15, 14, 16, 15, 17, 14, 14, 15, 16, 16, 14, 16, 15, 14, 16, 15, 14, 18, 16, 17, 17, 15, 18, 21, 15, 14, 14, 17, 14, 18, 16, 16, 15, 16, 18, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 342 120 [16, 16, 17, 14, 16, 15, 14, 16, 16, 15, 15, 15, 14, 15, 15, 16, 13, 15, 15, 16, 16, 15, 17, 14, 16, 19, 15, 17, 17, 15, 18, 16, 15, 15, 19, 19, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 342 160 [15, 16, 16, 20, 15, 16, 16, 16, 15, 15, 16, 16, 17, 17, 16, 15, 18, 16, 18, 16, 16, 18, 16, 15, 17, 18, 17, 16, 16, 16, 15, 16, 16, 15, 15, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 342 200 [18, 16, 15, 15, 14, 15, 17, 16, 15, 18, 16, 17, 16, 15, 16, 18, 16, 14, 15, 16, 15, 16, 15, 14, 18, 15, 16, 16, 19, 15, 16, 16, 17, 16, 15, 15, 15, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 342 240 [18, 15, 15, 17, 17, 15, 15, 15, 17, 17, 16, 16, 15, 19, 15, 16, 15, 17, 15, 15, 17, 15, 17, 15, 19, 16, 15, 16, 15, 15, 15, 14, 17, 16, 15, 14, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 342 280 [14, 15, 17, 20, 16, 17, 14, 18, 16, 16, 15, 15, 15, 17, 16, 17, 15, 15, 18, 16, 16, 13, 15, 16, 16, 15, 15, 17, 15, 19, 15, 15, 16, 15, 16, 16, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 343
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 342 320 [16, 22, 16, 17, 16, 16, 16, 14, 17, 17, 14, 15, 16, 16, 15, 15, 15, 15, 17, 15, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 343
    intro y hy hN
    by_cases h0 : y < 1
    · obtain rfl : y = 0 := by omega
      exact good_of_flags (n := 19) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h1 : y < 41
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 343 1 [15, 16, 15, 16, 16, 16, 15, 16, 16, 15, 15, 15, 17, 16, 14, 14, 17, 16, 16, 16, 16, 17, 17, 16, 16, 16, 17, 15, 17, 17, 16, 16, 16, 16, 15, 14, 15, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h41 : y < 81
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 343 41 [16, 16, 17, 16, 17, 17, 17, 14, 16, 15, 15, 15, 15, 15, 16, 15, 16, 16, 14, 15, 15, 15, 16, 15, 15, 14, 16, 15, 15, 15, 15, 18, 16, 16, 16, 14, 16, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h81 : y < 121
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 343 81 [16, 16, 18, 16, 16, 14, 17, 17, 17, 15, 16, 15, 14, 14, 16, 15, 16, 17, 18, 16, 16, 15, 16, 17, 15, 18, 17, 16, 17, 17, 15, 15, 15, 15, 14, 17, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h121 : y < 161
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 343 121 [17, 16, 14, 14, 14, 16, 16, 15, 14, 15, 17, 16, 16, 16, 15, 15, 14, 15, 14, 15, 16, 15, 16, 18, 16, 15, 17, 14, 16, 15, 16, 16, 17, 16, 15, 17, 18, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h161 : y < 201
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 343 161 [16, 16, 16, 15, 17, 14, 16, 15, 15, 15, 17, 16, 15, 15, 16, 14, 16, 17, 15, 16, 16, 15, 18, 17, 15, 16, 16, 15, 15, 16, 17, 15, 15, 15, 16, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h201 : y < 241
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 343 201 [17, 16, 15, 15, 16, 16, 17, 16, 16, 17, 14, 16, 16, 15, 18, 14, 16, 16, 15, 18, 15, 16, 17, 15, 17, 15, 14, 16, 15, 16, 15, 17, 17, 16, 15, 16, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h241 : y < 281
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 343 241 [16, 14, 14, 15, 18, 17, 15, 15, 15, 16, 15, 15, 15, 15, 16, 15, 15, 15, 15, 16, 15, 16, 16, 15, 17, 17, 15, 18, 15, 15, 20, 14, 19, 15, 16, 15, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h281 : y < 321
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 343 281 [17, 15, 16, 15, 15, 16, 16, 15, 15, 16, 15, 16, 18, 16, 15, 18, 14, 15, 17, 14, 14, 16, 15, 15, 16, 15, 14, 18, 14, 15, 16, 15, 15, 17, 15, 15, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h321 : y < 344
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 343 321 [14, 15, 15, 16, 15, 15, 16, 17, 16, 16, 19, 16, 15, 17, 17, 15, 16, 14, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 344
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 344 0 [17, 15, 14, 15, 20, 17, 14, 15, 14, 16, 15, 16, 15, 16, 15, 18, 16, 15, 15, 15, 15, 16, 14, 18, 14, 15, 16, 17, 15, 16, 19, 15, 15, 17, 19, 17, 17, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 344 40 [15, 15, 15, 15, 17, 17, 14, 14, 16, 14, 16, 15, 14, 15, 15, 15, 15, 15, 15, 15, 15, 14, 16, 16, 18, 17, 15, 15, 15, 16, 14, 15, 16, 16, 17, 14, 18, 15, 15, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 344 80 [16, 15, 16, 15, 17, 16, 16, 17, 17, 15, 17, 15, 16, 16, 16, 16, 14, 14, 16, 19, 14, 17, 15, 14, 16, 18, 16, 17, 15, 17, 15, 15, 16, 13, 14, 15, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 344 120 [16, 18, 15, 17, 19, 16, 16, 16, 22, 15, 15, 14, 15, 16, 15, 16, 14, 17, 16, 14, 13, 17, 17, 21, 16, 17, 15, 15, 14, 17, 16, 16, 15, 16, 16, 18, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 344 160 [20, 14, 14, 17, 15, 14, 14, 15, 19, 14, 16, 18, 15, 16, 15, 15, 17, 15, 14, 15, 15, 16, 15, 18, 17, 17, 16, 16, 15, 16, 16, 14, 15, 16, 16, 17, 18, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 344 200 [16, 17, 17, 17, 17, 14, 17, 14, 16, 16, 17, 17, 16, 17, 15, 15, 15, 16, 15, 18, 15, 15, 14, 16, 16, 15, 15, 16, 17, 15, 15, 14, 15, 18, 13, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 344 240 [14, 15, 15, 15, 15, 15, 17, 14, 18, 16, 15, 16, 14, 17, 13, 17, 16, 16, 16, 15, 16, 14, 14, 16, 15, 17, 15, 17, 15, 14, 18, 17, 15, 15, 18, 17, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 344 280 [16, 17, 16, 16, 15, 16, 15, 15, 17, 18, 17, 13, 15, 16, 17, 16, 15, 15, 16, 14, 16, 15, 14, 17, 15, 15, 16, 20, 17, 15, 15, 16, 15, 14, 15, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 345
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 344 320 [17, 16, 16, 14, 14, 16, 16, 15, 17, 15, 16, 17, 17, 16, 16, 15, 15, 19, 17, 16, 17, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 345
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 345 0 [17, 17, 15, 15, 18, 15, 14, 16, 17, 14, 15, 14, 18, 16, 15, 15, 17, 16, 16, 15, 15, 16, 18, 18, 14, 16, 16, 17, 16, 15, 16, 18, 15, 17, 16, 17, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 345 40 [16, 16, 15, 16, 16, 15, 16, 15, 16, 14, 15, 16, 15, 15, 14, 14, 17, 15, 15, 16, 16, 17, 16, 15, 14, 17, 17, 19, 15, 15, 15, 17, 16, 15, 17, 14, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 345 80 [15, 15, 15, 15, 15, 16, 17, 16, 18, 17, 15, 15, 16, 15, 14, 17, 15, 18, 15, 18, 17, 14, 14, 15, 17, 17, 16, 15, 17, 16, 17, 15, 19, 15, 15, 17, 14, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 345 120 [15, 16, 19, 17, 14, 17, 15, 19, 15, 15, 16, 15, 15, 16, 17, 15, 16, 16, 17, 17, 16, 16, 15, 18, 17, 18, 17, 18, 16, 16, 15, 16, 18, 15, 16, 14, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 345 160 [17, 16, 18, 16, 15, 15, 17, 17, 17, 17, 16, 18, 14, 15, 15, 18, 16, 14, 16, 17, 15, 16, 18, 15, 16, 17, 14, 15, 17, 16, 17, 15, 16, 16, 15, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 345 200 [16, 17, 14, 18, 15, 17, 17, 15, 16, 15, 20, 16, 15, 15, 15, 19, 15, 15, 16, 18, 15, 18, 16, 14, 15, 14, 16, 17, 15, 18, 16, 17, 15, 15, 16, 16, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 345 240 [15, 15, 16, 16, 17, 16, 17, 15, 15, 16, 15, 15, 15, 16, 16, 14, 15, 15, 15, 14, 16, 16, 18, 15, 15, 15, 16, 16, 15, 17, 16, 18, 16, 14, 16, 16, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 345 280 [15, 16, 16, 18, 14, 20, 16, 16, 16, 15, 16, 14, 15, 16, 15, 17, 17, 16, 17, 14, 16, 16, 16, 14, 17, 19, 17, 18, 15, 16, 15, 15, 14, 20, 14, 18, 17, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 346
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 345 320 [17, 17, 15, 15, 15, 15, 16, 15, 15, 15, 17, 17, 17, 15, 15, 17, 16, 16, 14, 16, 19, 16, 18, 17, 15, 25] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 346
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 346 0 [14, 15, 15, 18, 14, 15, 16, 15, 17, 19, 15, 15, 16, 17, 17, 17, 16, 15, 18, 16, 15, 14, 16, 14, 15, 14, 14, 15, 17, 17, 16, 14, 16, 16, 17, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 346 40 [18, 16, 16, 15, 15, 16, 16, 15, 15, 15, 18, 15, 16, 17, 16, 15, 16, 15, 17, 17, 18, 15, 17, 15, 16, 16, 15, 15, 16, 16, 17, 15, 16, 18, 15, 16, 16, 15, 13, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 346 80 [15, 15, 14, 15, 15, 16, 15, 16, 17, 16, 17, 15, 15, 14, 15, 15, 15, 15, 15, 17, 15, 14, 15, 17, 15, 15, 17, 16, 15, 14, 16, 16, 17, 16, 16, 15, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 346 120 [14, 17, 20, 17, 15, 16, 15, 15, 16, 19, 15, 16, 15, 15, 15, 16, 15, 15, 19, 15, 15, 15, 15, 15, 15, 15, 14, 15, 15, 14, 15, 15, 14, 15, 16, 16, 18, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 346 160 [16, 16, 14, 19, 17, 14, 17, 16, 16, 15, 17, 15, 15, 18, 16, 19, 15, 16, 16, 15, 16, 16, 17, 15, 17, 17, 15, 15, 14, 17, 16, 17, 15, 16, 17, 18, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 346 200 [16, 16, 16, 16, 14, 15, 17, 17, 15, 15, 17, 17, 15, 13, 14, 14, 15, 15, 15, 16, 18, 15, 15, 15, 16, 15, 15, 14, 16, 16, 16, 16, 16, 15, 16, 19, 15, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 346 240 [20, 15, 15, 19, 15, 17, 15, 20, 16, 16, 18, 16, 14, 17, 16, 16, 15, 18, 16, 17, 19, 15, 15, 17, 16, 17, 15, 16, 15, 14, 16, 19, 17, 14, 15, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 346 280 [15, 17, 15, 16, 18, 17, 15, 18, 16, 16, 15, 15, 15, 16, 17, 16, 15, 15, 16, 15, 19, 16, 15, 14, 17, 15, 17, 16, 18, 15, 15, 16, 15, 15, 16, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 347
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 346 320 [17, 16, 15, 15, 16, 15, 17, 16, 18, 17, 15, 17, 17, 16, 14, 14, 14, 20, 17, 17, 15, 15, 17, 16, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 347
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 347 0 [19, 16, 16, 16, 19, 15, 17, 15, 18, 14, 18, 15, 17, 19, 19, 15, 14, 16, 14, 18, 16, 16, 16, 16, 16, 16, 15, 15, 14, 16, 16, 15, 14, 17, 15, 16, 14, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 347 40 [20, 16, 14, 14, 17, 14, 17, 15, 15, 17, 16, 15, 14, 16, 16, 15, 17, 16, 15, 16, 20, 16, 16, 14, 18, 16, 16, 16, 18, 15, 13, 20, 16, 16, 15, 15, 14, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 347 80 [14, 14, 15, 16, 15, 15, 15, 17, 18, 14, 16, 15, 13, 16, 16, 17, 15, 16, 15, 16, 14, 16, 15, 14, 16, 17, 15, 14, 16, 16, 16, 15, 17, 15, 15, 15, 17, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 347 120 [19, 15, 16, 15, 15, 16, 16, 16, 16, 16, 18, 16, 16, 16, 15, 16, 18, 14, 14, 16, 16, 15, 16, 16, 15, 15, 16, 14, 14, 16, 15, 16, 16, 17, 16, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 347 160 [15, 15, 16, 19, 14, 14, 16, 14, 14, 15, 15, 16, 15, 17, 16, 15, 16, 15, 17, 15, 16, 16, 16, 14, 18, 16, 16, 15, 16, 16, 15, 18, 14, 16, 17, 18, 15, 18, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 347 200 [17, 14, 16, 16, 15, 15, 15, 15, 19, 17, 18, 16, 15, 17, 15, 15, 15, 16, 15, 15, 14, 15, 16, 16, 15, 15, 17, 16, 16, 16, 17, 15, 18, 16, 14, 15, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 347 240 [18, 18, 15, 15, 14, 17, 18, 17, 16, 16, 16, 14, 15, 14, 16, 15, 16, 14, 16, 15, 17, 16, 16, 14, 16, 17, 15, 16, 17, 14, 17, 15, 17, 20, 19, 14, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 347 280 [15, 15, 16, 15, 16, 15, 14, 17, 16, 16, 16, 14, 18, 15, 15, 16, 13, 15, 16, 16, 17, 22, 17, 17, 16, 15, 17, 16, 16, 18, 16, 16, 18, 15, 17, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 348
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 347 320 [15, 16, 16, 16, 13, 15, 15, 15, 15, 14, 14, 16, 15, 16, 14, 15, 15, 16, 15, 15, 17, 15, 15, 15, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 348
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 348 0 [17, 15, 16, 17, 14, 15, 16, 16, 15, 15, 17, 15, 15, 17, 17, 15, 17, 16, 18, 14, 16, 15, 14, 17, 16, 16, 16, 14, 16, 16, 15, 14, 16, 17, 23, 16, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 348 40 [14, 15, 16, 19, 19, 20, 15, 15, 16, 16, 17, 15, 15, 16, 15, 16, 16, 14, 16, 15, 18, 16, 15, 16, 16, 15, 13, 15, 17, 15, 17, 16, 14, 16, 15, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 348 80 [16, 15, 15, 15, 16, 16, 16, 17, 15, 16, 15, 15, 18, 15, 16, 14, 16, 16, 15, 15, 15, 17, 16, 14, 16, 18, 17, 18, 20, 16, 17, 14, 16, 17, 19, 15, 18, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 348 120 [17, 16, 15, 15, 15, 16, 15, 16, 15, 15, 15, 15, 17, 15, 16, 15, 18, 17, 16, 16, 17, 18, 17, 15, 14, 17, 16, 17, 17, 16, 18, 16, 15, 17, 18, 16, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 348 160 [16, 14, 16, 16, 15, 15, 15, 16, 15, 17, 17, 14, 14, 16, 14, 16, 14, 17, 15, 15, 16, 15, 16, 17, 14, 15, 16, 14, 15, 17, 15, 15, 15, 16, 16, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 348 200 [15, 17, 17, 16, 17, 14, 20, 17, 15, 14, 15, 17, 15, 16, 15, 15, 18, 16, 15, 16, 17, 15, 14, 17, 15, 16, 17, 16, 16, 15, 15, 16, 16, 15, 17, 15, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 348 240 [15, 17, 18, 15, 19, 16, 15, 16, 15, 14, 16, 16, 18, 14, 17, 15, 15, 18, 15, 15, 16, 17, 18, 20, 14, 16, 15, 16, 17, 15, 16, 15, 16, 15, 16, 16, 15, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 348 280 [14, 15, 17, 15, 17, 16, 16, 16, 16, 17, 16, 16, 18, 16, 14, 19, 16, 16, 18, 16, 15, 16, 15, 19, 15, 16, 14, 15, 15, 14, 15, 18, 16, 16, 15, 16, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 349
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 348 320 [16, 17, 14, 16, 17, 17, 17, 14, 16, 20, 17, 16, 15, 16, 15, 17, 17, 15, 17, 15, 15, 15, 15, 16, 14, 18, 14, 13, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 349
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 349 0 [18, 16, 15, 14, 15, 16, 14, 17, 14, 16, 16, 15, 15, 22, 16, 17, 20, 18, 15, 16, 14, 17, 15, 18, 15, 16, 16, 17, 15, 16, 14, 15, 15, 18, 18, 17, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 349 40 [18, 15, 16, 15, 16, 14, 17, 16, 16, 17, 15, 14, 16, 16, 17, 14, 19, 16, 15, 14, 15, 15, 18, 17, 14, 16, 17, 16, 16, 16, 16, 16, 14, 15, 15, 17, 15, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 349 80 [18, 14, 16, 16, 16, 20, 15, 16, 17, 17, 15, 15, 16, 16, 14, 16, 17, 16, 17, 15, 16, 15, 15, 17, 15, 17, 16, 17, 16, 16, 15, 16, 15, 17, 16, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 349 120 [17, 15, 15, 16, 14, 15, 16, 16, 16, 15, 15, 16, 16, 16, 13, 18, 15, 18, 15, 19, 20, 16, 14, 17, 15, 15, 15, 15, 16, 15, 17, 15, 14, 16, 17, 15, 17, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 349 160 [16, 14, 17, 14, 16, 15, 17, 15, 14, 16, 15, 14, 15, 14, 16, 15, 16, 16, 15, 16, 16, 15, 15, 17, 15, 15, 17, 16, 15, 14, 16, 14, 16, 15, 17, 14, 15, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 349 200 [16, 18, 17, 14, 15, 15, 17, 17, 15, 18, 16, 16, 17, 15, 15, 18, 15, 18, 15, 15, 16, 16, 17, 18, 14, 17, 15, 17, 14, 16, 14, 15, 14, 15, 15, 18, 15, 18, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 349 240 [15, 16, 18, 17, 14, 15, 14, 15, 14, 18, 15, 16, 18, 17, 16, 15, 14, 15, 14, 15, 15, 16, 15, 15, 13, 15, 14, 16, 16, 16, 18, 17, 16, 16, 19, 15, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 349 280 [16, 16, 17, 14, 16, 14, 16, 14, 18, 15, 15, 16, 16, 15, 16, 19, 15, 15, 16, 15, 17, 17, 15, 15, 15, 14, 17, 17, 14, 15, 17, 17, 16, 16, 15, 16, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 350
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 349 320 [15, 15, 15, 17, 16, 14, 15, 15, 17, 15, 15, 17, 16, 15, 17, 17, 17, 17, 17, 16, 17, 15, 14, 14, 15, 17, 13, 18, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
