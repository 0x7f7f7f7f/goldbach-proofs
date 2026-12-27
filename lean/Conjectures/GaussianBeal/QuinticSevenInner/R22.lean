import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL22 : List Nat := [426, 427, 428, 429, 430, 431, 432, 433, 434, 435]

set_option maxHeartbeats 0 in
theorem rowsOK22 : ∀ t ∈ rowsL22, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 426
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 426 0 [14, 15, 17, 17, 16, 14, 16, 16, 15, 16, 20, 16, 15, 15, 16, 15, 15, 16, 14, 17, 17, 16, 15, 14, 16, 15, 17, 16, 14, 16, 15, 15, 20, 15, 17, 15, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 426 40 [16, 16, 15, 16, 15, 15, 14, 18, 16, 18, 16, 16, 15, 15, 16, 14, 13, 16, 16, 17, 15, 17, 15, 16, 17, 18, 17, 14, 15, 17, 17, 16, 18, 16, 15, 16, 14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 426 80 [16, 16, 15, 15, 15, 15, 17, 17, 18, 16, 17, 16, 15, 15, 14, 16, 15, 17, 16, 15, 19, 14, 17, 18, 14, 16, 17, 15, 16, 15, 18, 17, 17, 16, 19, 18, 14, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 426 120 [17, 17, 16, 15, 21, 17, 14, 15, 14, 16, 18, 15, 16, 15, 16, 16, 17, 16, 14, 15, 16, 16, 17, 15, 16, 15, 15, 16, 16, 15, 14, 15, 15, 15, 16, 19, 16, 15, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 426 160 [15, 16, 16, 15, 15, 18, 16, 15, 17, 15, 17, 19, 15, 17, 16, 17, 16, 17, 14, 16, 15, 15, 15, 18, 16, 18, 15, 15, 15, 19, 15, 18, 15, 16, 17, 15, 16, 18, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 426 200 [15, 14, 17, 18, 16, 17, 17, 16, 16, 16, 15, 15, 15, 15, 15, 16, 15, 15, 16, 16, 16, 15, 17, 15, 17, 18, 15, 15, 17, 15, 18, 16, 15, 16, 16, 14, 18, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 426 240 [18, 19, 16, 16, 14, 15, 17, 15, 14, 15, 18, 16, 15, 15, 14, 15, 16, 14, 17, 14, 18, 16, 15, 16, 18, 19, 14, 14, 17, 16, 17, 16, 15, 16, 17, 16, 16, 19, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 426 280 [16, 15, 16, 14, 14, 16, 16, 14, 15, 15, 14, 19, 14, 16, 17, 16, 14, 16, 16, 15, 14, 16, 15, 17, 16, 14, 16, 17, 15, 17, 14, 18, 16, 16, 19, 17, 17, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 426 320 [16, 14, 14, 15, 16, 17, 17, 15, 15, 15, 15, 15, 15, 15, 18, 15, 16, 17, 19, 15, 16, 16, 15, 14, 15, 15, 16, 16, 15, 18, 15, 14, 15, 16, 16, 16, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 426 360 [14, 14, 18, 17, 17, 17, 15, 15, 22, 16, 17, 17, 15, 17, 15, 16, 17, 15, 15, 15, 16, 16, 17, 16, 15, 17, 16, 15, 14, 15, 18, 16, 16, 16, 14, 18, 16, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 427
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 426 400 [15, 15, 17, 15, 15, 15, 15, 16, 17, 14, 15, 15, 15, 17, 15, 16, 16, 16, 15, 17, 16, 16, 14, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 427
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 427 0 [17, 16, 15, 17, 18, 15, 14, 14, 15, 15, 15, 14, 16, 18, 16, 16, 14, 17, 16, 17, 16, 16, 15, 16, 19, 19, 16, 16, 15, 15, 16, 18, 14, 18, 14, 15, 17, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 427 40 [17, 15, 14, 15, 15, 15, 16, 15, 17, 17, 20, 14, 17, 15, 16, 16, 14, 14, 17, 14, 14, 15, 15, 18, 18, 16, 15, 14, 14, 18, 16, 16, 15, 16, 16, 15, 16, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 427 80 [15, 14, 16, 16, 18, 14, 17, 16, 15, 15, 16, 18, 16, 15, 16, 16, 20, 18, 15, 16, 15, 18, 17, 16, 18, 15, 16, 17, 16, 15, 16, 16, 15, 16, 14, 16, 16, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 427 120 [16, 14, 14, 15, 15, 15, 15, 14, 14, 13, 15, 16, 16, 16, 16, 16, 16, 18, 13, 17, 17, 17, 14, 16, 17, 16, 17, 18, 15, 16, 18, 19, 16, 22, 16, 15, 16, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 427 160 [15, 14, 18, 15, 17, 17, 15, 14, 17, 16, 16, 14, 16, 17, 16, 14, 15, 15, 16, 16, 17, 16, 16, 15, 15, 14, 15, 14, 16, 16, 18, 15, 16, 15, 18, 16, 16, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 427 200 [15, 17, 16, 16, 16, 15, 15, 18, 17, 15, 16, 17, 17, 17, 20, 16, 15, 15, 17, 17, 15, 16, 15, 16, 15, 16, 16, 15, 13, 16, 16, 17, 18, 17, 15, 15, 17, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 427 240 [14, 19, 16, 15, 16, 17, 15, 15, 15, 21, 16, 14, 15, 17, 16, 18, 15, 15, 16, 17, 16, 16, 18, 16, 15, 16, 17, 17, 16, 17, 14, 15, 19, 16, 19, 20, 16, 18, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 427 280 [15, 17, 16, 16, 15, 16, 17, 16, 14, 15, 17, 19, 18, 15, 15, 16, 17, 15, 14, 18, 16, 18, 16, 17, 16, 15, 16, 15, 15, 15, 14, 14, 14, 16, 18, 16, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 427 320 [15, 13, 15, 17, 15, 15, 16, 15, 16, 16, 18, 16, 14, 15, 16, 16, 16, 16, 16, 16, 17, 18, 15, 16, 16, 15, 18, 15, 19, 15, 14, 16, 15, 17, 13, 16, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 427 360 [14, 19, 15, 17, 15, 18, 15, 14, 16, 15, 17, 16, 14, 14, 15, 16, 19, 14, 16, 17, 16, 16, 14, 15, 18, 16, 16, 16, 15, 19, 14, 18, 16, 14, 17, 17, 15, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 428
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 427 400 [15, 14, 16, 15, 16, 15, 16, 16, 15, 16, 14, 14, 17, 17, 15, 16, 15, 17, 16, 16, 14, 15, 15, 15, 17, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 428
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 428 0 [14, 16, 17, 16, 17, 14, 15, 15, 15, 15, 17, 16, 17, 18, 17, 14, 16, 15, 17, 18, 19, 15, 17, 15, 17, 16, 15, 17, 15, 15, 15, 16, 19, 15, 14, 16, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 428 40 [15, 18, 16, 15, 14, 15, 16, 15, 17, 14, 17, 17, 16, 22, 17, 15, 14, 18, 18, 18, 17, 15, 15, 18, 16, 15, 15, 15, 17, 19, 17, 15, 14, 18, 18, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 428 80 [16, 17, 16, 18, 20, 15, 15, 18, 15, 15, 17, 14, 16, 17, 15, 16, 18, 16, 15, 15, 18, 15, 16, 18, 16, 16, 14, 14, 15, 14, 15, 16, 16, 15, 19, 17, 16, 13, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 428 120 [18, 13, 14, 17, 16, 15, 17, 15, 15, 15, 14, 15, 17, 17, 15, 18, 17, 16, 16, 15, 14, 16, 18, 19, 15, 14, 15, 15, 15, 15, 15, 16, 13, 14, 15, 15, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 428 160 [15, 16, 16, 17, 17, 15, 15, 16, 16, 17, 14, 15, 16, 16, 15, 15, 16, 14, 16, 17, 16, 16, 17, 14, 16, 16, 15, 17, 15, 14, 16, 16, 16, 15, 15, 16, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 428 200 [17, 18, 16, 16, 16, 15, 15, 16, 17, 16, 16, 18, 16, 15, 20, 16, 17, 16, 17, 17, 18, 15, 14, 15, 16, 15, 16, 14, 16, 14, 16, 15, 16, 15, 15, 16, 17, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 428 240 [15, 15, 17, 15, 15, 17, 18, 15, 14, 15, 15, 16, 17, 16, 16, 15, 17, 15, 16, 14, 16, 16, 17, 16, 15, 15, 16, 15, 16, 16, 15, 15, 15, 16, 15, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 428 280 [15, 17, 14, 14, 18, 19, 15, 14, 16, 15, 16, 16, 15, 15, 17, 18, 14, 16, 17, 14, 16, 15, 16, 17, 16, 14, 15, 17, 18, 16, 16, 15, 15, 15, 15, 15, 15, 21, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 428 320 [14, 17, 15, 16, 15, 17, 15, 19, 15, 16, 17, 15, 16, 17, 19, 16, 15, 15, 17, 15, 17, 16, 14, 14, 14, 14, 17, 15, 15, 15, 14, 15, 17, 14, 15, 14, 17, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 428 360 [14, 16, 16, 15, 18, 14, 15, 14, 15, 16, 15, 15, 17, 17, 15, 16, 15, 15, 16, 16, 15, 18, 16, 17, 14, 15, 16, 15, 15, 16, 18, 17, 16, 16, 16, 16, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 429
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 428 400 [14, 14, 15, 16, 16, 16, 16, 16, 17, 15, 16, 14, 14, 19, 16, 16, 17, 17, 16, 15, 15, 15, 13, 19, 16, 17, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 429
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 429 0 [15, 17, 15, 15, 16, 16, 14, 17, 16, 15, 16, 15, 14, 15, 16, 17, 19, 16, 14, 15, 17, 15, 15, 15, 17, 15, 15, 14, 14, 14, 15, 17, 16, 17, 14, 15, 14, 15, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 429 40 [15, 14, 15, 15, 15, 17, 15, 17, 16, 14, 17, 16, 17, 15, 17, 17, 17, 17, 18, 14, 16, 16, 16, 15, 17, 16, 15, 15, 17, 17, 17, 15, 14, 15, 16, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 429 80 [16, 16, 14, 16, 15, 15, 16, 16, 15, 15, 15, 16, 16, 14, 17, 14, 15, 16, 18, 15, 15, 19, 15, 17, 15, 14, 16, 18, 15, 15, 14, 18, 16, 17, 18, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 429 120 [15, 16, 14, 17, 14, 17, 16, 14, 14, 16, 16, 17, 16, 16, 18, 16, 16, 16, 15, 14, 17, 17, 17, 17, 15, 17, 18, 15, 15, 15, 15, 15, 15, 15, 14, 17, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 429 160 [17, 15, 17, 16, 17, 15, 15, 16, 15, 18, 18, 16, 18, 16, 15, 18, 16, 15, 17, 17, 16, 16, 18, 16, 17, 15, 17, 16, 17, 15, 15, 16, 15, 15, 16, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 429 200 [15, 16, 16, 17, 18, 14, 14, 17, 16, 17, 14, 19, 14, 15, 15, 15, 16, 18, 18, 15, 17, 15, 15, 17, 15, 15, 16, 17, 16, 16, 14, 15, 14, 16, 17, 17, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 429 240 [15, 16, 17, 15, 15, 17, 18, 15, 15, 15, 17, 21, 17, 15, 16, 16, 16, 17, 16, 16, 17, 15, 15, 15, 14, 15, 18, 14, 15, 15, 17, 14, 14, 14, 16, 15, 14, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 429 280 [16, 17, 15, 16, 15, 15, 16, 17, 15, 17, 17, 15, 15, 14, 16, 16, 17, 16, 17, 17, 17, 16, 15, 16, 17, 17, 17, 16, 16, 17, 16, 18, 17, 15, 16, 15, 15, 15, 22, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 429 320 [16, 17, 16, 15, 18, 17, 16, 15, 15, 19, 17, 15, 14, 17, 15, 15, 15, 16, 14, 16, 20, 16, 16, 16, 16, 15, 17, 15, 16, 15, 16, 16, 15, 17, 16, 15, 14, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 429 360 [15, 15, 17, 16, 16, 18, 16, 18, 16, 16, 15, 14, 16, 17, 15, 19, 15, 16, 15, 16, 16, 15, 16, 14, 16, 18, 16, 16, 14, 15, 16, 16, 16, 14, 16, 17, 15, 19, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 430
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 429 400 [16, 16, 15, 17, 16, 15, 17, 15, 15, 15, 15, 16, 14, 15, 16, 16, 16, 15, 16, 16, 15, 16, 14, 16, 15, 15, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 430
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 430 0 [15, 15, 16, 18, 15, 17, 16, 17, 15, 16, 18, 14, 15, 22, 17, 16, 15, 14, 16, 17, 16, 16, 14, 16, 15, 16, 18, 16, 15, 15, 16, 16, 15, 15, 15, 16, 18, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 430 40 [14, 18, 16, 15, 14, 16, 15, 15, 17, 16, 18, 17, 15, 17, 15, 15, 16, 15, 19, 15, 14, 18, 15, 16, 18, 16, 18, 15, 17, 17, 15, 16, 17, 14, 17, 18, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 430 80 [17, 15, 16, 15, 14, 20, 16, 15, 15, 16, 18, 15, 17, 16, 17, 14, 15, 15, 15, 14, 15, 14, 19, 15, 16, 13, 15, 17, 14, 17, 16, 14, 17, 15, 15, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 430 120 [17, 15, 17, 17, 16, 17, 15, 15, 16, 16, 17, 15, 17, 15, 14, 16, 19, 17, 15, 15, 15, 18, 16, 15, 14, 15, 16, 15, 16, 15, 15, 17, 17, 15, 16, 14, 17, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 430 160 [18, 15, 15, 17, 16, 16, 17, 15, 19, 16, 15, 15, 15, 16, 16, 17, 17, 17, 15, 15, 17, 15, 17, 16, 15, 16, 17, 15, 16, 17, 15, 19, 15, 15, 15, 15, 14, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 430 200 [14, 20, 16, 17, 15, 16, 15, 16, 15, 15, 17, 16, 15, 16, 16, 15, 16, 18, 15, 17, 17, 15, 15, 16, 16, 16, 17, 14, 17, 21, 17, 16, 18, 15, 16, 14, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 430 240 [15, 18, 17, 15, 17, 16, 16, 16, 15, 16, 15, 15, 16, 18, 17, 14, 15, 16, 16, 16, 17, 15, 15, 15, 15, 15, 20, 15, 17, 16, 15, 17, 18, 15, 16, 17, 13, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 430 280 [16, 16, 15, 14, 15, 15, 17, 17, 16, 16, 16, 15, 16, 17, 15, 17, 16, 18, 15, 17, 16, 16, 15, 16, 15, 17, 16, 14, 15, 16, 16, 15, 17, 15, 16, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 430 320 [19, 16, 14, 16, 17, 15, 16, 15, 16, 16, 15, 15, 15, 20, 16, 17, 16, 16, 16, 14, 15, 17, 17, 17, 17, 13, 15, 16, 17, 15, 18, 17, 18, 16, 15, 14, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 430 360 [14, 18, 15, 16, 17, 15, 15, 16, 17, 17, 17, 16, 17, 15, 15, 16, 16, 15, 17, 16, 15, 16, 18, 17, 15, 21, 16, 15, 14, 14, 15, 16, 16, 14, 18, 15, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 431
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 430 400 [15, 18, 17, 15, 15, 16, 13, 15, 15, 15, 14, 14, 15, 17, 15, 14, 16, 17, 14, 15, 16, 15, 17, 15, 15, 16, 17, 16, 16, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 431
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 431 0 [16, 14, 15, 16, 16, 15, 16, 14, 16, 17, 14, 16, 16, 16, 16, 16, 19, 15, 14, 15, 16, 16, 15, 15, 16, 14, 18, 14, 14, 17, 15, 17, 17, 14, 15, 16, 15, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 431 40 [15, 15, 17, 14, 15, 16, 16, 15, 15, 16, 17, 14, 15, 17, 15, 16, 14, 16, 16, 15, 16, 16, 15, 15, 15, 15, 15, 15, 14, 15, 14, 16, 16, 17, 17, 15, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 431 80 [16, 15, 15, 15, 16, 16, 15, 16, 18, 14, 14, 16, 17, 17, 15, 14, 15, 15, 15, 16, 16, 15, 15, 17, 15, 15, 15, 16, 17, 16, 16, 16, 16, 18, 18, 16, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 431 120 [17, 18, 14, 16, 15, 16, 17, 15, 17, 16, 18, 15, 14, 15, 17, 16, 15, 16, 15, 14, 17, 16, 16, 16, 15, 15, 14, 15, 15, 14, 15, 15, 16, 15, 15, 16, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 431 160 [17, 16, 16, 15, 16, 14, 17, 15, 14, 16, 16, 15, 16, 15, 15, 17, 16, 15, 14, 16, 20, 18, 15, 16, 15, 19, 17, 17, 14, 16, 16, 16, 16, 16, 14, 16, 16, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 431 200 [16, 17, 18, 15, 15, 15, 17, 15, 16, 16, 15, 14, 15, 16, 17, 15, 13, 14, 15, 15, 18, 15, 15, 15, 17, 15, 15, 15, 17, 18, 16, 17, 15, 15, 14, 14, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 431 240 [16, 17, 15, 14, 15, 15, 15, 15, 17, 17, 20, 15, 20, 17, 15, 15, 17, 17, 17, 19, 15, 16, 15, 16, 15, 16, 19, 17, 15, 15, 17, 14, 16, 18, 18, 16, 17, 14, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 431 280 [16, 15, 17, 15, 16, 16, 16, 14, 14, 16, 17, 16, 16, 16, 15, 16, 15, 18, 17, 15, 15, 17, 17, 15, 15, 15, 15, 17, 15, 16, 16, 19, 17, 18, 15, 14, 18, 20, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 431 320 [17, 16, 15, 16, 16, 16, 17, 16, 15, 14, 16, 17, 15, 16, 14, 16, 17, 16, 15, 16, 16, 16, 16, 18, 15, 17, 16, 16, 17, 15, 16, 16, 19, 15, 17, 16, 15, 19, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 431 360 [17, 18, 18, 16, 15, 15, 16, 14, 17, 17, 16, 16, 15, 14, 20, 15, 13, 17, 17, 18, 17, 16, 15, 15, 16, 17, 16, 16, 16, 15, 14, 14, 16, 16, 14, 15, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 432
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 431 400 [15, 19, 14, 15, 16, 16, 15, 16, 16, 15, 16, 17, 14, 18, 16, 15, 14, 15, 16, 16, 14, 15, 16, 16, 16, 14, 16, 15, 14, 16, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 432
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 432 0 [17, 13, 18, 17, 21, 15, 17, 16, 17, 16, 14, 16, 19, 15, 19, 16, 16, 17, 15, 17, 17, 20, 15, 16, 15, 16, 15, 17, 17, 15, 16, 14, 17, 14, 16, 17, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 432 40 [16, 15, 20, 15, 17, 16, 15, 17, 15, 16, 16, 14, 19, 14, 17, 17, 14, 15, 17, 17, 15, 16, 15, 14, 17, 15, 15, 18, 17, 16, 18, 14, 15, 14, 14, 17, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 432 80 [17, 16, 16, 16, 15, 19, 16, 16, 16, 17, 15, 16, 15, 16, 14, 15, 18, 16, 17, 15, 16, 16, 15, 18, 16, 15, 17, 18, 14, 17, 16, 15, 15, 19, 17, 16, 15, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 432 120 [16, 16, 16, 15, 17, 20, 16, 16, 14, 15, 17, 16, 15, 15, 14, 19, 15, 15, 17, 16, 16, 16, 15, 15, 14, 15, 16, 16, 15, 16, 15, 15, 15, 16, 15, 16, 16, 14, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 432 160 [15, 14, 17, 17, 18, 16, 15, 15, 16, 14, 15, 17, 14, 13, 18, 16, 15, 15, 14, 16, 18, 14, 15, 20, 15, 18, 17, 15, 14, 15, 15, 18, 19, 16, 18, 16, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 432 200 [16, 14, 17, 15, 17, 15, 17, 17, 15, 17, 20, 15, 15, 16, 17, 16, 14, 16, 16, 16, 18, 16, 15, 16, 17, 19, 14, 15, 15, 16, 15, 15, 17, 14, 14, 18, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 432 240 [18, 15, 15, 18, 15, 15, 14, 15, 16, 18, 15, 16, 16, 16, 14, 14, 16, 14, 15, 18, 15, 17, 15, 16, 17, 15, 15, 14, 16, 16, 16, 17, 16, 16, 17, 16, 15, 14, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 432 280 [16, 16, 18, 16, 18, 16, 16, 17, 16, 16, 17, 16, 17, 18, 16, 17, 19, 15, 16, 16, 14, 15, 16, 14, 14, 14, 15, 14, 17, 16, 15, 15, 16, 17, 16, 14, 14, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 432 320 [16, 16, 15, 19, 16, 15, 15, 16, 16, 17, 16, 15, 16, 16, 18, 15, 15, 16, 15, 17, 14, 16, 17, 16, 15, 16, 16, 17, 14, 16, 15, 18, 17, 14, 16, 16, 15, 17, 18, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 432 360 [16, 15, 15, 19, 16, 14, 14, 14, 14, 17, 15, 14, 15, 15, 15, 17, 14, 17, 16, 14, 15, 16, 16, 16, 17, 18, 16, 16, 14, 15, 18, 16, 18, 17, 15, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 432
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 432 400 [16, 16, 17, 15, 15, 18, 17, 15, 17, 15, 16, 15, 16, 14, 16, 17, 15, 16, 18, 16, 15, 15, 15, 15, 17, 17, 16, 15, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h432 : y < 433
    · obtain rfl : y = 432 := by omega
      exact good_of_flags (n := 17) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    exfalso
    omega
  · -- row 433
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 433 0 [17, 15, 17, 14, 16, 15, 15, 15, 16, 17, 15, 13, 16, 19, 16, 15, 16, 14, 17, 15, 17, 17, 16, 17, 15, 18, 16, 18, 15, 17, 20, 15, 18, 16, 15, 17, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 433 40 [14, 18, 16, 16, 14, 15, 16, 15, 16, 15, 15, 17, 21, 16, 14, 18, 16, 15, 17, 15, 17, 15, 16, 16, 15, 15, 15, 15, 17, 16, 16, 19, 16, 15, 16, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 433 80 [16, 16, 15, 14, 18, 15, 17, 17, 17, 17, 16, 14, 16, 16, 15, 16, 16, 16, 16, 19, 16, 15, 17, 16, 18, 16, 17, 16, 16, 15, 15, 14, 17, 18, 18, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 433 120 [15, 16, 15, 18, 15, 15, 15, 15, 16, 14, 19, 16, 15, 16, 16, 16, 15, 18, 15, 15, 18, 17, 16, 15, 16, 17, 15, 16, 17, 16, 18, 15, 16, 14, 15, 18, 19, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 433 160 [19, 14, 15, 18, 15, 17, 15, 16, 15, 16, 19, 13, 16, 16, 15, 17, 16, 14, 15, 16, 16, 15, 16, 16, 15, 15, 16, 18, 17, 15, 15, 17, 14, 16, 14, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 433 200 [17, 17, 15, 16, 14, 14, 15, 16, 17, 16, 15, 17, 18, 19, 16, 16, 20, 17, 16, 16, 15, 16, 16, 15, 16, 16, 16, 17, 16, 15, 19, 17, 15, 14, 15, 13, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 433 240 [16, 14, 16, 16, 14, 15, 14, 15, 17, 15, 15, 14, 16, 15, 17, 15, 16, 17, 16, 16, 17, 15, 18, 18, 16, 17, 15, 16, 16, 15, 17, 16, 17, 15, 20, 17, 15, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 433 280 [15, 16, 16, 16, 15, 17, 16, 15, 18, 15, 15, 16, 16, 15, 16, 15, 16, 17, 16, 16, 14, 15, 14, 17, 15, 15, 18, 15, 16, 17, 14, 16, 16, 16, 16, 17, 14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 433 320 [15, 15, 14, 16, 15, 21, 15, 18, 18, 14, 15, 16, 15, 17, 15, 15, 16, 15, 18, 19, 18, 15, 14, 15, 16, 15, 18, 15, 16, 16, 17, 14, 16, 15, 15, 14, 17, 17, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 433 360 [17, 17, 15, 15, 18, 15, 16, 16, 15, 15, 16, 17, 16, 16, 16, 16, 14, 14, 15, 16, 15, 15, 17, 15, 18, 17, 16, 14, 17, 16, 16, 16, 16, 17, 15, 16, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 434
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 433 400 [15, 15, 17, 15, 16, 15, 14, 16, 15, 16, 14, 16, 18, 17, 18, 15, 14, 18, 16, 16, 15, 16, 16, 15, 16, 14, 18, 17, 15, 17, 17, 15, 15, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 434
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 434 0 [15, 18, 17, 18, 15, 16, 16, 15, 16, 15, 14, 14, 16, 18, 18, 16, 17, 15, 18, 15, 17, 15, 15, 15, 17, 19, 16, 16, 15, 15, 16, 16, 16, 14, 16, 18, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 434 40 [16, 15, 16, 14, 15, 15, 16, 18, 17, 16, 14, 16, 14, 16, 17, 15, 15, 16, 18, 16, 15, 16, 16, 16, 15, 14, 15, 15, 18, 14, 15, 15, 15, 16, 16, 16, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 434 80 [15, 17, 16, 15, 14, 17, 18, 15, 16, 15, 16, 17, 17, 17, 14, 16, 14, 16, 15, 14, 16, 15, 16, 14, 16, 17, 19, 15, 18, 16, 17, 15, 18, 14, 15, 17, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 434 120 [17, 18, 14, 15, 17, 15, 15, 18, 15, 18, 15, 15, 15, 17, 16, 15, 16, 16, 15, 15, 15, 15, 17, 15, 18, 13, 17, 15, 14, 17, 16, 16, 16, 15, 18, 14, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 434 160 [14, 16, 14, 17, 15, 14, 18, 16, 15, 16, 17, 15, 15, 15, 17, 16, 17, 15, 16, 15, 15, 16, 16, 14, 15, 16, 16, 14, 15, 16, 16, 16, 18, 14, 14, 15, 18, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 434 200 [17, 16, 18, 15, 17, 16, 15, 15, 15, 16, 15, 15, 16, 18, 16, 16, 16, 16, 16, 16, 16, 17, 17, 15, 15, 15, 17, 16, 19, 15, 16, 15, 15, 15, 15, 15, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 434 240 [14, 16, 17, 16, 15, 15, 17, 16, 15, 15, 17, 16, 16, 16, 15, 16, 17, 16, 16, 16, 19, 15, 16, 14, 16, 16, 17, 14, 14, 16, 15, 17, 15, 17, 16, 17, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 434 280 [17, 16, 16, 16, 14, 15, 17, 16, 16, 15, 15, 17, 16, 17, 17, 16, 15, 17, 16, 15, 17, 14, 18, 16, 15, 13, 15, 15, 15, 14, 17, 15, 15, 16, 16, 15, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 434 320 [15, 16, 18, 18, 17, 17, 15, 15, 16, 16, 16, 17, 18, 15, 15, 16, 17, 22, 15, 15, 17, 16, 17, 16, 16, 15, 17, 15, 15, 16, 15, 18, 17, 15, 15, 16, 15, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 434 360 [17, 17, 13, 16, 15, 15, 15, 17, 16, 15, 14, 16, 16, 17, 14, 14, 14, 14, 17, 15, 16, 15, 19, 15, 20, 14, 15, 17, 15, 14, 17, 14, 18, 15, 15, 17, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 435
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 434 400 [16, 17, 15, 18, 14, 16, 15, 15, 17, 15, 17, 15, 17, 15, 15, 16, 15, 15, 14, 17, 16, 14, 16, 14, 20, 16, 15, 14, 16, 16, 15, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 435
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 435 0 [17, 16, 18, 17, 16, 17, 18, 15, 16, 17, 17, 15, 16, 15, 16, 16, 15, 15, 17, 15, 14, 16, 15, 16, 17, 18, 21, 14, 15, 15, 14, 15, 16, 15, 16, 15, 17, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 435 40 [16, 14, 15, 15, 17, 17, 14, 14, 16, 17, 15, 15, 19, 14, 19, 19, 15, 17, 19, 16, 17, 16, 15, 17, 16, 17, 16, 16, 14, 15, 16, 15, 16, 16, 16, 16, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 435 80 [17, 15, 15, 15, 14, 15, 15, 15, 16, 15, 16, 15, 15, 15, 14, 14, 17, 15, 16, 15, 15, 17, 14, 16, 15, 16, 16, 15, 16, 18, 17, 16, 14, 17, 15, 17, 17, 15, 16, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 435 120 [17, 16, 16, 14, 19, 19, 16, 18, 15, 16, 15, 16, 14, 16, 16, 16, 16, 17, 19, 14, 17, 15, 16, 15, 15, 16, 17, 15, 14, 14, 16, 15, 15, 18, 15, 17, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 435 160 [15, 15, 16, 15, 16, 14, 15, 18, 15, 15, 17, 16, 16, 15, 17, 15, 15, 15, 19, 16, 15, 19, 17, 14, 15, 15, 15, 15, 15, 15, 15, 18, 17, 15, 15, 21, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 435 200 [14, 16, 15, 16, 18, 15, 15, 16, 16, 15, 14, 17, 15, 16, 15, 16, 15, 15, 16, 18, 15, 15, 16, 16, 14, 14, 15, 14, 16, 15, 17, 17, 17, 15, 18, 17, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 435 240 [19, 18, 18, 16, 16, 16, 16, 18, 16, 18, 17, 15, 15, 18, 13, 15, 18, 17, 18, 16, 14, 15, 14, 17, 15, 15, 17, 16, 14, 17, 14, 16, 15, 16, 17, 15, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 435 280 [15, 17, 15, 16, 16, 20, 15, 15, 16, 16, 15, 19, 15, 15, 15, 15, 17, 16, 16, 16, 16, 16, 16, 19, 16, 15, 19, 16, 17, 16, 16, 15, 16, 16, 19, 14, 16, 16, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 435 320 [15, 15, 14, 16, 16, 14, 16, 15, 14, 15, 18, 15, 15, 14, 15, 15, 18, 18, 15, 15, 16, 16, 16, 16, 17, 15, 13, 15, 14, 16, 16, 15, 16, 15, 17, 16, 15, 19, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 435 360 [18, 17, 15, 16, 17, 16, 16, 16, 16, 17, 18, 16, 16, 15, 16, 16, 14, 15, 15, 16, 15, 15, 17, 15, 16, 14, 14, 14, 15, 16, 18, 15, 15, 14, 16, 17, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 436
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 435 400 [17, 16, 16, 15, 14, 19, 16, 16, 16, 15, 15, 16, 16, 16, 17, 16, 14, 17, 18, 15, 14, 18, 17, 17, 17, 18, 16, 15, 16, 17, 15, 17, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
