import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL17 : List Nat := [373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]

set_option maxHeartbeats 0 in
theorem rowsOK17 : ∀ t ∈ rowsL17, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 373
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 373 0 [14, 17, 16, 16, 15, 15, 15, 17, 15, 15, 16, 17, 20, 18, 15, 15, 15, 17, 15, 15, 15, 13, 15, 16, 18, 16, 15, 16, 14, 13, 18, 15, 16, 17, 16, 15, 19, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 373 40 [16, 17, 14, 15, 16, 16, 17, 17, 14, 17, 16, 16, 17, 16, 17, 16, 15, 15, 16, 16, 16, 17, 15, 19, 15, 15, 16, 17, 17, 14, 17, 16, 17, 16, 16, 16, 16, 18, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 373 80 [17, 16, 15, 16, 15, 15, 17, 17, 15, 14, 16, 17, 18, 16, 15, 16, 15, 15, 14, 14, 14, 15, 15, 15, 15, 14, 15, 15, 15, 16, 15, 15, 16, 15, 16, 17, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 373 120 [15, 17, 14, 16, 15, 15, 15, 18, 16, 16, 17, 16, 17, 15, 15, 16, 19, 17, 15, 18, 17, 14, 17, 16, 16, 15, 15, 16, 16, 16, 16, 15, 15, 16, 17, 14, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 373 160 [16, 16, 19, 16, 16, 18, 15, 15, 17, 19, 16, 15, 14, 15, 16, 16, 17, 15, 16, 16, 16, 18, 14, 14, 15, 17, 17, 14, 15, 14, 15, 16, 15, 18, 15, 16, 16, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 373 200 [15, 16, 17, 16, 18, 16, 15, 15, 17, 17, 15, 15, 15, 17, 19, 14, 17, 17, 15, 18, 15, 15, 15, 15, 15, 15, 14, 15, 17, 17, 15, 18, 15, 15, 15, 15, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 373 240 [15, 15, 15, 15, 16, 15, 17, 16, 15, 15, 15, 18, 15, 14, 15, 15, 16, 18, 15, 17, 17, 15, 16, 16, 16, 14, 15, 14, 15, 15, 14, 16, 14, 15, 17, 18, 14, 17, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 373 280 [16, 18, 15, 16, 15, 15, 15, 15, 15, 15, 17, 15, 17, 16, 15, 16, 14, 17, 15, 17, 16, 16, 16, 15, 16, 14, 17, 16, 15, 15, 15, 16, 17, 14, 16, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 373 320 [15, 16, 15, 16, 17, 16, 16, 16, 14, 16, 15, 16, 15, 15, 15, 18, 18, 15, 16, 15, 14, 17, 15, 15, 15, 14, 17, 17, 16, 15, 18, 16, 18, 17, 16, 16, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 374
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 373 360 [16, 15, 14, 14, 16, 15, 15, 16, 16, 18, 14, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 374
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 374 0 [15, 15, 15, 15, 17, 15, 16, 16, 15, 16, 15, 17, 18, 18, 15, 14, 16, 16, 16, 15, 14, 16, 15, 16, 15, 15, 14, 17, 17, 16, 17, 17, 15, 14, 17, 18, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 374 40 [16, 16, 18, 15, 17, 18, 14, 15, 17, 15, 15, 14, 16, 15, 15, 17, 15, 17, 16, 17, 16, 15, 14, 20, 16, 17, 18, 17, 16, 15, 23, 17, 16, 16, 17, 17, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 374 80 [16, 15, 17, 17, 15, 15, 15, 14, 17, 15, 16, 14, 16, 16, 15, 16, 16, 18, 16, 15, 16, 19, 14, 16, 14, 14, 18, 16, 16, 16, 17, 16, 16, 16, 14, 16, 17, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 374 120 [16, 15, 15, 15, 18, 16, 17, 16, 17, 16, 15, 16, 15, 17, 16, 16, 16, 15, 16, 15, 16, 14, 19, 15, 14, 17, 15, 16, 16, 19, 15, 16, 15, 20, 15, 16, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 374 160 [16, 15, 15, 15, 16, 14, 16, 15, 16, 16, 18, 16, 16, 15, 16, 14, 14, 15, 15, 15, 18, 17, 15, 18, 16, 15, 15, 18, 14, 18, 15, 15, 17, 17, 15, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 374 200 [14, 15, 16, 16, 16, 16, 14, 15, 17, 16, 17, 15, 14, 17, 16, 16, 16, 15, 16, 15, 16, 14, 14, 17, 15, 15, 16, 17, 16, 16, 17, 17, 15, 17, 15, 18, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 374 240 [20, 16, 18, 15, 16, 16, 18, 19, 16, 15, 15, 14, 16, 16, 15, 16, 16, 17, 15, 16, 17, 16, 15, 15, 14, 16, 18, 16, 15, 15, 15, 17, 13, 15, 15, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 374 280 [16, 15, 15, 15, 15, 14, 15, 17, 17, 16, 14, 19, 16, 15, 15, 15, 16, 16, 15, 16, 17, 17, 17, 15, 17, 14, 16, 15, 15, 19, 15, 16, 16, 14, 19, 14, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 374 320 [15, 16, 14, 17, 15, 14, 15, 15, 16, 17, 15, 14, 14, 19, 14, 15, 16, 18, 16, 15, 15, 16, 15, 14, 15, 16, 15, 16, 18, 16, 17, 15, 16, 15, 19, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 375
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 374 360 [18, 16, 16, 16, 16, 17, 16, 16, 17, 16, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 375
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 375 0 [17, 16, 20, 15, 16, 18, 16, 16, 15, 15, 18, 14, 16, 16, 14, 14, 15, 19, 14, 15, 17, 15, 18, 15, 16, 14, 15, 15, 16, 15, 15, 15, 17, 16, 15, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 375 40 [17, 16, 15, 15, 14, 15, 14, 16, 15, 14, 14, 18, 16, 16, 16, 14, 15, 14, 15, 15, 16, 20, 15, 15, 14, 16, 15, 17, 17, 15, 16, 16, 14, 16, 15, 14, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 375 80 [16, 15, 16, 14, 16, 17, 16, 15, 17, 18, 18, 17, 16, 15, 15, 14, 18, 17, 16, 15, 14, 14, 15, 17, 16, 14, 15, 15, 15, 15, 16, 14, 15, 17, 16, 16, 15, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 375 120 [17, 14, 17, 15, 16, 15, 14, 18, 18, 15, 17, 20, 15, 16, 17, 18, 15, 15, 16, 16, 15, 17, 16, 14, 14, 16, 16, 15, 14, 14, 17, 18, 15, 14, 16, 15, 16, 19, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 375 160 [17, 15, 15, 18, 16, 16, 15, 13, 15, 15, 18, 14, 16, 17, 17, 19, 15, 15, 17, 16, 15, 17, 17, 17, 15, 20, 15, 16, 17, 15, 17, 18, 17, 16, 15, 15, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 375 200 [15, 17, 15, 17, 14, 15, 17, 16, 15, 16, 14, 16, 16, 15, 15, 14, 16, 15, 16, 14, 15, 18, 16, 15, 16, 15, 15, 16, 16, 17, 15, 18, 21, 15, 15, 17, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 375 240 [15, 21, 17, 15, 17, 15, 16, 15, 15, 15, 15, 15, 16, 17, 18, 16, 15, 15, 17, 15, 17, 15, 16, 16, 17, 14, 16, 16, 17, 15, 16, 15, 15, 16, 15, 14, 15, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 375 280 [17, 17, 16, 14, 15, 18, 15, 15, 15, 14, 14, 16, 16, 16, 17, 16, 16, 17, 18, 16, 16, 15, 17, 16, 15, 16, 15, 19, 14, 14, 16, 17, 17, 15, 17, 18, 16, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 375 320 [19, 16, 14, 16, 19, 15, 16, 14, 17, 16, 16, 15, 15, 16, 17, 17, 16, 14, 17, 15, 15, 16, 15, 18, 16, 15, 15, 16, 17, 15, 14, 18, 17, 16, 15, 16, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 376
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 375 360 [15, 15, 17, 14, 16, 16, 18, 16, 18, 14, 15, 15, 16, 14, 15, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 376
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 376 0 [18, 14, 17, 18, 14, 17, 15, 15, 16, 17, 16, 15, 14, 16, 15, 15, 16, 14, 16, 17, 16, 16, 16, 16, 15, 19, 17, 15, 15, 15, 16, 16, 17, 16, 17, 16, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 376 40 [16, 15, 16, 19, 19, 14, 18, 16, 15, 14, 16, 16, 19, 18, 14, 16, 14, 16, 19, 16, 16, 14, 16, 17, 15, 15, 16, 17, 14, 25, 17, 17, 16, 17, 15, 17, 16, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 376 80 [15, 17, 15, 15, 16, 15, 15, 16, 15, 23, 15, 16, 15, 15, 14, 15, 16, 17, 18, 14, 18, 16, 16, 15, 16, 16, 15, 16, 17, 18, 16, 17, 16, 17, 15, 16, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 376 120 [14, 15, 15, 15, 14, 17, 15, 14, 16, 15, 14, 16, 16, 14, 14, 17, 16, 16, 15, 14, 17, 16, 15, 17, 15, 17, 15, 16, 15, 17, 15, 15, 15, 18, 16, 16, 18, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 376 160 [14, 18, 18, 15, 15, 16, 15, 15, 15, 15, 16, 16, 17, 15, 17, 15, 20, 18, 15, 14, 17, 16, 17, 17, 18, 15, 15, 15, 16, 19, 15, 14, 17, 15, 16, 14, 18, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 376 200 [15, 20, 17, 17, 16, 15, 15, 16, 17, 15, 15, 16, 14, 15, 15, 16, 15, 16, 16, 17, 19, 14, 15, 16, 17, 15, 16, 15, 17, 15, 14, 18, 15, 15, 18, 16, 17, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 376 240 [15, 16, 15, 17, 15, 17, 22, 16, 14, 14, 15, 20, 15, 16, 14, 15, 15, 18, 18, 15, 15, 16, 16, 15, 16, 16, 16, 15, 20, 15, 17, 16, 14, 18, 18, 17, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 376 280 [16, 16, 18, 15, 16, 16, 14, 16, 15, 16, 17, 15, 17, 15, 16, 15, 16, 16, 16, 16, 15, 15, 16, 17, 15, 16, 16, 16, 15, 14, 15, 16, 14, 15, 17, 15, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 376 320 [16, 14, 17, 15, 17, 17, 19, 16, 16, 17, 15, 18, 15, 16, 14, 15, 18, 14, 14, 16, 15, 17, 18, 16, 15, 16, 15, 16, 18, 16, 14, 16, 15, 17, 15, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 377
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 376 360 [16, 15, 13, 17, 15, 16, 16, 16, 15, 17, 16, 16, 17, 14, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 377
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 377 0 [16, 17, 18, 15, 15, 18, 15, 13, 15, 18, 16, 15, 15, 17, 17, 16, 16, 15, 14, 17, 16, 17, 15, 15, 18, 16, 16, 17, 18, 15, 16, 18, 17, 15, 15, 17, 14, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 377 40 [16, 19, 16, 15, 14, 16, 15, 18, 15, 16, 16, 17, 14, 16, 15, 15, 16, 14, 15, 15, 18, 16, 15, 16, 17, 17, 14, 15, 13, 16, 15, 15, 18, 15, 16, 16, 16, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 377 80 [17, 17, 16, 16, 17, 18, 15, 15, 15, 18, 15, 17, 17, 20, 16, 14, 16, 17, 16, 15, 18, 14, 16, 16, 17, 15, 16, 15, 16, 14, 17, 15, 15, 16, 15, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 377 120 [16, 15, 15, 16, 16, 15, 14, 15, 18, 14, 14, 14, 16, 15, 16, 16, 16, 18, 15, 18, 15, 14, 17, 17, 17, 14, 18, 15, 16, 16, 15, 15, 16, 17, 20, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 377 160 [19, 17, 15, 19, 16, 14, 16, 14, 17, 17, 18, 14, 15, 18, 16, 17, 18, 14, 15, 17, 15, 15, 15, 16, 17, 15, 16, 16, 16, 14, 15, 18, 15, 16, 15, 17, 15, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 377 200 [15, 15, 15, 17, 14, 16, 15, 17, 16, 15, 21, 17, 17, 17, 16, 15, 17, 15, 15, 14, 16, 14, 16, 16, 16, 18, 18, 15, 15, 15, 16, 16, 17, 17, 16, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 377 240 [17, 15, 15, 15, 14, 15, 16, 17, 16, 16, 13, 14, 15, 15, 15, 16, 17, 16, 15, 15, 15, 14, 16, 16, 18, 14, 16, 14, 16, 15, 16, 17, 16, 16, 16, 17, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 377 280 [15, 17, 14, 16, 15, 15, 15, 17, 16, 15, 15, 18, 15, 15, 15, 17, 17, 16, 14, 14, 16, 17, 16, 16, 15, 15, 16, 17, 18, 17, 14, 17, 15, 15, 15, 16, 17, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 377 320 [16, 15, 15, 15, 15, 15, 15, 17, 18, 18, 15, 17, 15, 17, 17, 16, 17, 16, 16, 15, 15, 15, 15, 16, 16, 17, 15, 16, 18, 15, 17, 15, 19, 15, 15, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 378
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 377 360 [15, 15, 17, 16, 16, 15, 16, 16, 15, 18, 16, 14, 14, 14, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 378
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 378 0 [17, 16, 16, 14, 15, 19, 15, 15, 16, 17, 20, 15, 18, 16, 14, 16, 15, 15, 17, 15, 15, 16, 18, 16, 16, 17, 15, 17, 16, 15, 17, 18, 18, 16, 15, 15, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 378 40 [18, 18, 15, 17, 17, 14, 15, 20, 16, 15, 17, 15, 14, 16, 15, 17, 17, 15, 15, 15, 17, 14, 18, 14, 15, 16, 15, 15, 16, 17, 14, 16, 15, 15, 17, 15, 18, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 378 80 [18, 18, 15, 15, 17, 15, 15, 16, 16, 15, 23, 15, 17, 16, 17, 16, 14, 16, 16, 16, 15, 15, 15, 16, 16, 16, 15, 18, 15, 17, 14, 18, 15, 16, 14, 15, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 378 120 [13, 16, 14, 15, 15, 16, 16, 17, 14, 18, 16, 15, 17, 17, 17, 16, 14, 18, 17, 16, 16, 15, 17, 17, 15, 15, 15, 15, 16, 16, 16, 14, 15, 16, 16, 16, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 378 160 [14, 14, 17, 16, 16, 15, 15, 14, 17, 15, 17, 17, 18, 17, 14, 17, 16, 15, 18, 15, 14, 17, 17, 13, 15, 16, 15, 16, 15, 17, 15, 16, 15, 16, 16, 18, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 378 200 [15, 15, 16, 15, 16, 16, 20, 16, 17, 16, 16, 16, 14, 16, 16, 15, 17, 16, 15, 15, 15, 18, 19, 16, 19, 21, 15, 15, 15, 17, 17, 16, 15, 15, 17, 14, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 378 240 [15, 16, 16, 17, 14, 16, 16, 15, 15, 16, 17, 16, 16, 17, 15, 18, 15, 16, 14, 17, 17, 14, 16, 16, 15, 18, 16, 17, 16, 16, 15, 16, 20, 18, 15, 15, 14, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 378 280 [15, 16, 18, 15, 17, 15, 17, 18, 16, 15, 17, 17, 15, 14, 14, 16, 13, 17, 15, 16, 17, 15, 16, 15, 16, 16, 17, 15, 17, 16, 16, 14, 17, 16, 17, 15, 18, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 378 320 [14, 17, 14, 18, 16, 16, 17, 15, 15, 17, 15, 15, 17, 16, 15, 15, 16, 17, 18, 14, 17, 15, 15, 15, 14, 16, 17, 16, 15, 14, 15, 16, 16, 16, 16, 19, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 379
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 378 360 [14, 15, 16, 15, 15, 18, 14, 15, 18, 17, 15, 15, 15, 17, 16, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 379
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 379 0 [16, 15, 17, 15, 16, 14, 15, 16, 15, 18, 17, 16, 18, 17, 15, 17, 17, 16, 15, 16, 17, 16, 17, 15, 14, 14, 15, 17, 17, 16, 16, 19, 17, 14, 16, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 379 40 [15, 14, 17, 15, 16, 18, 17, 14, 15, 16, 18, 16, 16, 17, 19, 16, 16, 15, 18, 20, 15, 15, 16, 17, 16, 16, 14, 16, 16, 18, 14, 16, 15, 16, 15, 16, 16, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 379 80 [16, 17, 14, 15, 16, 16, 14, 16, 15, 16, 15, 16, 15, 17, 14, 15, 16, 16, 17, 17, 15, 16, 15, 17, 15, 15, 15, 15, 14, 15, 19, 17, 15, 15, 19, 17, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 379 120 [17, 15, 17, 16, 18, 16, 15, 15, 17, 16, 15, 16, 18, 15, 18, 14, 15, 16, 15, 18, 16, 16, 16, 15, 17, 14, 18, 16, 15, 15, 15, 15, 16, 16, 15, 15, 16, 21, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 379 160 [14, 16, 16, 15, 15, 15, 17, 14, 16, 18, 14, 15, 16, 15, 16, 15, 15, 16, 18, 17, 14, 16, 16, 18, 15, 16, 16, 16, 14, 16, 16, 15, 16, 16, 15, 16, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 379 200 [17, 16, 16, 16, 15, 17, 16, 15, 15, 17, 18, 17, 16, 16, 15, 15, 16, 15, 16, 16, 15, 15, 15, 15, 14, 16, 16, 17, 16, 16, 15, 15, 17, 17, 19, 17, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 379 240 [16, 16, 16, 15, 16, 15, 17, 19, 17, 15, 16, 17, 16, 15, 15, 16, 16, 15, 17, 19, 15, 15, 15, 17, 17, 17, 15, 15, 16, 16, 17, 16, 14, 14, 16, 16, 15, 19, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 379 280 [17, 15, 16, 16, 17, 16, 15, 16, 16, 15, 17, 15, 17, 15, 15, 15, 18, 16, 16, 16, 15, 15, 15, 16, 14, 16, 15, 17, 17, 18, 15, 17, 16, 15, 23, 16, 16, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 379 320 [16, 17, 15, 15, 19, 15, 15, 18, 17, 14, 15, 16, 14, 18, 15, 16, 16, 17, 14, 16, 16, 15, 19, 18, 16, 15, 14, 18, 16, 18, 14, 17, 15, 15, 17, 16, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 380
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 379 360 [15, 15, 15, 15, 16, 15, 19, 16, 16, 15, 15, 15, 16, 17, 17, 15, 17, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 380
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 380 0 [19, 16, 16, 16, 15, 15, 16, 15, 15, 18, 14, 16, 15, 14, 16, 15, 16, 15, 15, 16, 15, 15, 14, 16, 15, 15, 16, 15, 15, 17, 17, 16, 17, 15, 16, 16, 14, 16, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 380 40 [16, 15, 16, 15, 16, 16, 15, 17, 15, 15, 16, 13, 16, 16, 17, 14, 17, 15, 15, 16, 16, 18, 16, 17, 15, 17, 14, 16, 16, 15, 16, 15, 19, 16, 16, 17, 15, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 380 80 [15, 17, 14, 15, 16, 14, 16, 15, 14, 14, 15, 16, 15, 17, 15, 16, 17, 14, 16, 14, 15, 15, 18, 18, 15, 17, 14, 15, 18, 14, 15, 17, 15, 17, 16, 17, 14, 16, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 380 120 [17, 18, 16, 16, 15, 16, 16, 15, 15, 17, 15, 16, 15, 17, 16, 17, 16, 15, 16, 16, 15, 15, 16, 15, 15, 17, 16, 15, 16, 14, 17, 18, 15, 15, 15, 15, 16, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 380 160 [15, 15, 15, 17, 16, 16, 18, 16, 15, 17, 14, 15, 16, 18, 17, 18, 16, 15, 15, 17, 16, 17, 15, 15, 15, 17, 17, 16, 15, 15, 16, 17, 16, 18, 18, 16, 14, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 380 200 [15, 16, 15, 16, 17, 15, 15, 15, 15, 16, 16, 15, 19, 15, 18, 16, 14, 14, 17, 15, 14, 15, 15, 15, 16, 16, 16, 16, 16, 15, 16, 14, 15, 17, 14, 15, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 380 240 [16, 15, 15, 16, 15, 16, 17, 15, 18, 16, 16, 17, 17, 16, 15, 16, 16, 14, 15, 18, 16, 15, 16, 15, 17, 14, 14, 19, 17, 16, 15, 16, 16, 16, 15, 16, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 380 280 [17, 14, 17, 15, 15, 15, 16, 17, 17, 15, 15, 16, 17, 15, 19, 16, 14, 16, 16, 17, 18, 17, 16, 16, 17, 17, 15, 14, 14, 17, 15, 15, 17, 16, 17, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 380 320 [18, 14, 16, 19, 14, 15, 17, 14, 15, 16, 15, 16, 16, 18, 18, 17, 15, 19, 15, 19, 15, 15, 16, 14, 14, 16, 15, 18, 18, 15, 16, 15, 15, 17, 17, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 381
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 380 360 [16, 16, 21, 15, 16, 16, 16, 18, 16, 15, 18, 16, 15, 15, 18, 16, 14, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 381
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 381 0 [17, 16, 15, 17, 15, 17, 17, 15, 15, 17, 16, 15, 17, 17, 15, 15, 14, 15, 18, 17, 16, 15, 16, 15, 14, 14, 16, 15, 17, 15, 15, 16, 14, 17, 14, 16, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 381 40 [16, 15, 15, 17, 15, 17, 17, 18, 16, 17, 17, 15, 17, 16, 18, 16, 16, 16, 18, 15, 17, 18, 15, 14, 16, 15, 16, 15, 16, 15, 15, 15, 16, 20, 14, 16, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 381 80 [14, 16, 18, 16, 16, 16, 15, 14, 16, 20, 17, 16, 15, 15, 17, 16, 17, 15, 15, 15, 16, 16, 15, 18, 16, 15, 15, 16, 15, 15, 15, 16, 17, 15, 16, 16, 14, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 381 120 [15, 15, 15, 15, 14, 16, 15, 17, 15, 15, 19, 19, 14, 15, 16, 17, 15, 19, 15, 15, 17, 16, 16, 15, 16, 15, 15, 16, 15, 21, 15, 15, 15, 17, 15, 17, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 381 160 [15, 15, 15, 14, 16, 16, 14, 17, 15, 16, 15, 17, 16, 16, 16, 14, 16, 15, 19, 16, 16, 16, 16, 15, 15, 14, 15, 16, 15, 14, 15, 16, 16, 17, 15, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 381 200 [14, 15, 18, 15, 15, 15, 15, 18, 15, 16, 15, 15, 16, 16, 17, 17, 17, 16, 16, 15, 15, 16, 15, 17, 17, 17, 16, 18, 15, 16, 15, 16, 16, 14, 16, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 381 240 [15, 17, 17, 15, 17, 16, 15, 16, 20, 16, 14, 15, 15, 16, 15, 14, 15, 18, 15, 16, 14, 16, 15, 16, 16, 16, 16, 14, 16, 14, 16, 16, 15, 17, 18, 16, 14, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 381 280 [14, 17, 18, 15, 17, 16, 16, 16, 16, 15, 17, 16, 16, 15, 15, 15, 17, 18, 15, 17, 16, 17, 17, 17, 15, 16, 14, 15, 16, 17, 16, 16, 17, 15, 17, 16, 14, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 381 320 [18, 15, 15, 17, 14, 16, 16, 15, 15, 16, 15, 16, 15, 17, 15, 17, 16, 15, 16, 15, 15, 14, 16, 15, 15, 17, 15, 15, 18, 16, 16, 15, 16, 16, 15, 15, 14, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 382
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 381 360 [15, 17, 16, 17, 15, 14, 18, 14, 19, 17, 17, 17, 14, 18, 14, 15, 16, 15, 17, 17, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 382
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 382 0 [17, 15, 16, 17, 15, 15, 17, 17, 16, 16, 16, 15, 16, 15, 16, 19, 15, 18, 17, 15, 16, 15, 16, 16, 15, 17, 17, 14, 15, 16, 15, 15, 16, 17, 15, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 382 40 [16, 19, 16, 15, 14, 17, 16, 16, 15, 15, 15, 15, 14, 17, 15, 15, 18, 15, 14, 16, 17, 15, 16, 17, 13, 16, 15, 15, 15, 16, 17, 15, 16, 16, 15, 14, 16, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 382 80 [15, 16, 16, 17, 18, 15, 16, 17, 14, 14, 17, 14, 16, 16, 17, 16, 15, 14, 17, 15, 17, 15, 16, 15, 17, 15, 16, 16, 17, 16, 14, 20, 17, 15, 15, 15, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 382 120 [15, 16, 14, 14, 16, 14, 15, 15, 16, 15, 16, 17, 16, 17, 15, 17, 15, 15, 17, 16, 16, 15, 15, 15, 18, 15, 16, 17, 15, 16, 15, 17, 15, 16, 16, 16, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 382 160 [16, 17, 15, 15, 14, 15, 15, 16, 17, 16, 15, 14, 15, 17, 14, 15, 17, 15, 15, 16, 16, 15, 16, 14, 14, 16, 14, 16, 19, 16, 17, 16, 17, 16, 20, 15, 15, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 382 200 [16, 16, 14, 15, 18, 16, 19, 15, 16, 15, 17, 15, 18, 15, 17, 16, 16, 15, 15, 15, 15, 15, 18, 16, 15, 14, 17, 17, 20, 20, 15, 14, 16, 16, 19, 16, 15, 16, 20, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 382 240 [16, 15, 16, 14, 13, 14, 16, 16, 16, 14, 14, 14, 14, 17, 17, 16, 16, 16, 17, 16, 16, 19, 17, 16, 17, 17, 16, 20, 16, 16, 14, 14, 17, 15, 16, 15, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 382 280 [16, 17, 15, 17, 17, 16, 15, 15, 14, 17, 17, 14, 14, 15, 16, 17, 14, 14, 16, 16, 15, 17, 15, 15, 14, 14, 15, 17, 16, 14, 20, 15, 17, 16, 14, 16, 15, 16, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 382 320 [16, 16, 14, 15, 15, 16, 16, 16, 15, 15, 15, 16, 16, 17, 17, 17, 17, 16, 18, 16, 15, 16, 16, 15, 16, 18, 18, 14, 17, 14, 16, 14, 17, 15, 15, 17, 15, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 376
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 382 360 [17, 17, 15, 15, 15, 16, 14, 17, 16, 16, 15, 13, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h376 : y < 377
    · obtain rfl : y = 376 := by omega
      exact good_of_flags (n := 17) gsOK [(2497, 2479, 3, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h377 : y < 383
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 382 377 [15, 17, 14, 19, 20, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 383
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 383 0 [14, 15, 17, 14, 14, 18, 16, 14, 15, 14, 19, 15, 14, 16, 16, 15, 15, 18, 17, 15, 16, 19, 17, 16, 15, 18, 16, 15, 19, 16, 15, 16, 15, 15, 15, 17, 17, 18, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 383 40 [15, 15, 16, 17, 17, 14, 15, 16, 15, 14, 16, 15, 19, 14, 16, 15, 19, 18, 15, 15, 16, 16, 14, 15, 15, 15, 16, 16, 18, 15, 15, 15, 15, 16, 16, 15, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 383 80 [17, 15, 15, 16, 16, 16, 16, 16, 18, 19, 17, 15, 14, 16, 14, 18, 16, 17, 16, 16, 15, 14, 15, 18, 16, 16, 15, 15, 16, 14, 16, 17, 15, 15, 15, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 383 120 [16, 15, 16, 16, 19, 14, 16, 18, 14, 16, 16, 19, 15, 14, 15, 15, 16, 13, 15, 15, 15, 17, 14, 15, 16, 14, 15, 19, 15, 16, 15, 18, 16, 15, 17, 16, 18, 16, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 383 160 [16, 14, 15, 15, 16, 15, 17, 17, 15, 16, 15, 14, 14, 18, 16, 17, 16, 15, 16, 15, 14, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 18, 17, 16, 14, 15, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 383 200 [17, 16, 16, 18, 15, 16, 15, 15, 16, 16, 16, 15, 16, 18, 17, 16, 16, 16, 18, 15, 17, 16, 15, 17, 14, 16, 17, 16, 16, 14, 15, 18, 15, 15, 15, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 383 240 [14, 16, 16, 15, 17, 17, 16, 14, 15, 17, 16, 15, 17, 19, 15, 15, 14, 16, 17, 16, 16, 16, 17, 16, 14, 16, 15, 16, 16, 18, 19, 17, 15, 17, 14, 15, 16, 15, 19, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 383 280 [18, 15, 15, 15, 15, 16, 18, 20, 17, 15, 14, 16, 15, 16, 16, 16, 16, 14, 16, 14, 16, 16, 15, 16, 16, 13, 18, 17, 16, 14, 19, 16, 16, 17, 16, 17, 17, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 383 320 [15, 15, 15, 20, 17, 15, 20, 15, 15, 15, 18, 16, 17, 16, 15, 17, 16, 17, 17, 16, 17, 17, 16, 16, 15, 18, 14, 17, 15, 17, 16, 17, 17, 17, 16, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 384
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 383 360 [16, 16, 16, 13, 16, 19, 15, 20, 15, 14, 15, 16, 15, 14, 15, 15, 15, 16, 15, 18, 18, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
