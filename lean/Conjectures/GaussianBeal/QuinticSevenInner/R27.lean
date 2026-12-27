import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL27 : List Nat := [474, 475, 476, 477, 478, 479, 480, 481, 482]

set_option maxHeartbeats 0 in
theorem rowsOK27 : ∀ t ∈ rowsL27, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 474
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 474 0 [16, 16, 17, 17, 16, 15, 15, 16, 14, 17, 14, 17, 16, 14, 19, 16, 15, 16, 14, 19, 16, 15, 15, 15, 15, 16, 16, 14, 15, 18, 15, 14, 16, 14, 16, 16, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 474 40 [16, 16, 16, 14, 15, 15, 16, 16, 14, 16, 16, 16, 16, 16, 16, 16, 17, 17, 15, 15, 16, 15, 15, 18, 14, 14, 14, 16, 16, 15, 14, 16, 19, 17, 15, 16, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 474 80 [16, 15, 15, 15, 17, 17, 15, 14, 16, 15, 16, 15, 17, 16, 15, 16, 19, 16, 15, 16, 15, 14, 15, 15, 16, 16, 16, 17, 18, 15, 15, 16, 16, 15, 18, 16, 15, 13, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 474 120 [17, 17, 16, 16, 15, 15, 15, 17, 15, 15, 15, 15, 18, 16, 14, 16, 16, 16, 17, 15, 20, 16, 16, 16, 15, 16, 16, 14, 15, 15, 17, 16, 15, 17, 15, 18, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 474 160 [16, 15, 16, 14, 15, 15, 16, 15, 16, 16, 14, 15, 20, 15, 16, 15, 20, 15, 15, 16, 17, 15, 16, 18, 16, 16, 17, 15, 16, 16, 15, 15, 15, 15, 17, 17, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 474 200 [17, 16, 17, 14, 16, 16, 16, 16, 13, 15, 17, 18, 16, 14, 16, 16, 15, 16, 16, 14, 16, 15, 16, 16, 16, 15, 17, 18, 15, 15, 17, 16, 16, 18, 17, 16, 15, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 474 240 [17, 14, 16, 17, 15, 17, 16, 16, 16, 16, 16, 16, 15, 18, 16, 17, 15, 17, 18, 16, 19, 18, 15, 19, 16, 17, 15, 16, 15, 16, 15, 16, 14, 16, 15, 15, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 474 280 [15, 15, 17, 14, 16, 18, 14, 16, 17, 15, 16, 15, 16, 15, 17, 16, 17, 15, 15, 15, 16, 16, 17, 14, 17, 15, 17, 16, 15, 17, 17, 15, 16, 16, 18, 15, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 474 320 [17, 14, 17, 15, 16, 16, 16, 14, 16, 14, 13, 15, 16, 15, 15, 17, 14, 16, 16, 15, 21, 16, 16, 16, 16, 15, 16, 17, 15, 16, 15, 16, 15, 14, 14, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 474 360 [16, 16, 16, 20, 15, 18, 15, 16, 15, 16, 16, 15, 15, 16, 15, 17, 14, 16, 15, 14, 19, 15, 16, 15, 15, 16, 16, 16, 15, 16, 15, 15, 16, 16, 15, 17, 14, 15, 21, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 474 400 [15, 17, 14, 16, 15, 15, 15, 17, 16, 15, 16, 15, 19, 16, 14, 15, 16, 15, 17, 16, 15, 17, 16, 17, 15, 16, 15, 16, 19, 16, 18, 16, 15, 17, 15, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 475
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 474 440 [13, 17, 16, 17, 16, 16, 17, 17, 15, 14, 14, 14, 17, 15, 15, 16, 14, 16, 14, 16, 14, 16, 15, 15, 16, 17, 14, 15, 15, 18, 17, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 475
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 475 0 [19, 17, 15, 16, 16, 13, 15, 15, 17, 17, 15, 16, 15, 17, 16, 16, 16, 16, 16, 16, 15, 16, 16, 16, 15, 17, 14, 17, 15, 17, 16, 15, 15, 14, 16, 16, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 475 40 [18, 17, 15, 15, 15, 14, 16, 14, 15, 16, 15, 17, 18, 15, 16, 16, 18, 15, 17, 16, 15, 18, 15, 16, 14, 20, 17, 16, 19, 16, 17, 17, 15, 16, 15, 14, 19, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 475 80 [16, 18, 16, 17, 16, 17, 15, 16, 16, 15, 18, 16, 15, 16, 14, 15, 16, 14, 17, 15, 17, 15, 14, 15, 18, 16, 15, 16, 14, 16, 16, 19, 15, 15, 19, 17, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 475 120 [18, 17, 15, 15, 16, 17, 16, 14, 16, 20, 16, 15, 17, 16, 16, 16, 15, 17, 18, 14, 16, 16, 14, 16, 15, 17, 15, 17, 17, 15, 15, 15, 16, 16, 15, 15, 18, 20, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 475 160 [15, 16, 15, 15, 16, 16, 18, 16, 16, 14, 16, 18, 16, 16, 17, 18, 17, 16, 14, 16, 16, 15, 14, 15, 16, 16, 17, 17, 14, 16, 16, 17, 15, 16, 16, 18, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 475 200 [16, 15, 15, 15, 16, 15, 15, 14, 16, 15, 14, 15, 14, 16, 16, 16, 18, 17, 17, 16, 17, 18, 15, 16, 15, 15, 15, 15, 15, 16, 14, 15, 17, 14, 17, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 475 240 [16, 15, 16, 15, 16, 16, 15, 17, 20, 16, 15, 16, 17, 15, 16, 18, 15, 16, 16, 15, 17, 16, 16, 16, 16, 17, 16, 16, 13, 16, 17, 16, 14, 14, 16, 17, 16, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 475 280 [15, 14, 17, 16, 14, 15, 15, 16, 16, 16, 15, 15, 18, 19, 15, 16, 16, 18, 15, 16, 15, 19, 17, 15, 14, 16, 17, 17, 16, 16, 15, 16, 15, 15, 17, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 475 320 [16, 16, 15, 16, 16, 17, 15, 16, 14, 15, 17, 16, 17, 15, 14, 19, 18, 16, 15, 15, 15, 20, 14, 15, 19, 15, 14, 17, 14, 16, 16, 17, 14, 15, 16, 18, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 475 360 [15, 15, 16, 16, 18, 14, 17, 15, 15, 16, 17, 13, 14, 16, 15, 16, 17, 15, 17, 16, 16, 15, 14, 15, 15, 15, 15, 15, 18, 17, 16, 16, 14, 15, 14, 15, 18, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 475 400 [15, 15, 17, 15, 15, 15, 14, 15, 16, 16, 15, 17, 16, 15, 15, 17, 15, 15, 16, 18, 18, 16, 15, 16, 16, 15, 15, 17, 15, 19, 15, 18, 14, 15, 17, 17, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 476
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 475 440 [15, 15, 16, 14, 16, 20, 16, 14, 15, 16, 14, 14, 14, 16, 16, 15, 16, 16, 16, 17, 13, 15, 16, 17, 15, 16, 15, 17, 14, 17, 15, 15, 17, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 476
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 476 0 [17, 16, 17, 15, 16, 15, 16, 16, 16, 15, 16, 17, 17, 17, 14, 15, 16, 19, 16, 19, 16, 15, 16, 17, 16, 17, 16, 15, 17, 15, 15, 15, 16, 15, 18, 16, 16, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 476 40 [16, 15, 17, 14, 15, 15, 16, 15, 18, 16, 14, 14, 15, 15, 15, 14, 19, 16, 16, 13, 15, 15, 16, 14, 15, 15, 15, 14, 15, 16, 14, 20, 15, 16, 15, 17, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 476 80 [16, 17, 19, 15, 16, 16, 17, 16, 15, 18, 15, 15, 16, 16, 15, 15, 15, 18, 16, 16, 17, 16, 16, 15, 15, 14, 14, 17, 20, 18, 17, 16, 15, 15, 16, 15, 16, 20, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 476 120 [16, 16, 15, 15, 17, 18, 15, 16, 17, 15, 15, 16, 16, 16, 15, 17, 16, 17, 15, 15, 15, 15, 16, 17, 15, 20, 16, 16, 16, 16, 16, 17, 19, 15, 14, 16, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 476 160 [16, 15, 15, 16, 18, 15, 16, 14, 15, 15, 16, 17, 17, 14, 14, 16, 18, 15, 15, 16, 16, 16, 17, 14, 16, 14, 14, 17, 17, 15, 18, 15, 16, 16, 16, 15, 18, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 476 200 [13, 15, 18, 20, 18, 19, 16, 15, 15, 15, 17, 15, 15, 14, 16, 15, 17, 17, 16, 17, 16, 16, 15, 16, 15, 16, 16, 16, 15, 16, 14, 17, 15, 20, 16, 15, 16, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 476 240 [15, 15, 17, 15, 15, 16, 14, 16, 15, 15, 15, 17, 19, 15, 18, 17, 16, 18, 16, 15, 16, 14, 17, 17, 16, 16, 15, 17, 17, 15, 18, 14, 15, 18, 15, 17, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 476 280 [17, 15, 15, 17, 15, 15, 16, 16, 15, 17, 15, 15, 18, 17, 16, 15, 16, 15, 15, 16, 15, 17, 16, 18, 15, 16, 18, 15, 16, 18, 15, 13, 15, 15, 15, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 476 320 [17, 17, 15, 15, 15, 16, 15, 14, 17, 16, 16, 15, 14, 17, 16, 16, 15, 15, 17, 16, 17, 15, 17, 15, 15, 16, 17, 16, 15, 15, 16, 14, 15, 19, 16, 16, 17, 14, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 476 360 [15, 15, 15, 15, 17, 16, 15, 16, 15, 15, 16, 16, 14, 15, 16, 16, 18, 16, 15, 18, 16, 20, 14, 15, 17, 17, 15, 15, 17, 16, 15, 18, 18, 15, 16, 17, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 476 400 [17, 15, 18, 19, 16, 16, 16, 16, 16, 16, 16, 14, 15, 16, 17, 16, 16, 15, 14, 19, 16, 16, 17, 16, 16, 16, 15, 15, 16, 18, 15, 15, 17, 14, 16, 15, 14, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 477
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 476 440 [16, 15, 19, 15, 15, 15, 16, 16, 15, 16, 15, 16, 17, 16, 16, 18, 21, 15, 14, 14, 16, 17, 17, 15, 16, 17, 14, 17, 17, 18, 16, 14, 16, 15, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 477
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 477 0 [19, 17, 14, 16, 15, 15, 14, 15, 14, 14, 16, 13, 16, 15, 16, 15, 15, 20, 16, 15, 15, 15, 18, 16, 19, 16, 16, 16, 17, 17, 17, 17, 16, 14, 18, 15, 17, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 477 40 [15, 15, 15, 15, 14, 17, 16, 16, 16, 17, 16, 16, 16, 15, 15, 16, 14, 15, 15, 18, 16, 16, 17, 15, 15, 14, 16, 15, 19, 15, 14, 16, 14, 15, 15, 17, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 477 80 [17, 15, 16, 16, 16, 15, 18, 18, 16, 16, 17, 16, 18, 16, 15, 22, 15, 13, 18, 17, 18, 16, 15, 15, 15, 16, 16, 15, 18, 16, 16, 16, 14, 15, 18, 15, 14, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 477 120 [15, 16, 15, 16, 15, 16, 16, 16, 15, 15, 15, 14, 16, 15, 17, 16, 17, 15, 16, 17, 14, 15, 17, 15, 17, 17, 17, 14, 16, 15, 17, 17, 16, 17, 16, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 477 160 [15, 16, 16, 15, 15, 16, 16, 15, 19, 15, 14, 16, 15, 15, 14, 16, 17, 14, 15, 15, 17, 18, 14, 17, 14, 15, 13, 16, 14, 14, 16, 14, 17, 16, 16, 15, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 477 200 [16, 14, 16, 15, 15, 17, 15, 16, 16, 17, 16, 15, 17, 17, 17, 16, 15, 16, 16, 14, 18, 15, 18, 15, 16, 16, 15, 17, 17, 15, 16, 16, 21, 15, 16, 14, 15, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 477 240 [19, 16, 15, 17, 15, 14, 15, 15, 15, 14, 17, 15, 14, 16, 15, 17, 15, 16, 17, 17, 16, 14, 16, 15, 19, 16, 15, 15, 17, 16, 15, 16, 17, 18, 17, 16, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 477 280 [15, 18, 17, 16, 15, 16, 15, 14, 20, 19, 16, 16, 16, 16, 17, 15, 16, 15, 16, 15, 17, 16, 17, 15, 15, 14, 15, 17, 16, 15, 17, 13, 15, 15, 14, 17, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 477 320 [14, 14, 14, 14, 14, 14, 17, 15, 15, 16, 14, 17, 15, 16, 17, 15, 17, 18, 15, 19, 17, 15, 18, 18, 20, 14, 14, 17, 15, 19, 18, 15, 16, 15, 16, 16, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 477 360 [14, 20, 17, 16, 15, 18, 15, 16, 15, 15, 18, 16, 13, 14, 15, 15, 16, 14, 16, 16, 17, 18, 16, 15, 15, 16, 16, 16, 16, 16, 16, 18, 16, 15, 16, 16, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 477 400 [15, 17, 14, 17, 14, 16, 15, 16, 17, 14, 14, 16, 14, 15, 18, 16, 15, 16, 15, 16, 15, 15, 15, 16, 15, 16, 17, 15, 16, 17, 16, 15, 15, 14, 15, 14, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 478
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 477 440 [16, 16, 15, 16, 20, 14, 18, 15, 16, 16, 17, 18, 18, 15, 18, 14, 16, 16, 17, 17, 15, 17, 14, 15, 17, 14, 17, 16, 15, 15, 15, 15, 15, 15, 16, 16, 17, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 478
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 478 0 [21, 18, 16, 16, 13, 16, 15, 15, 15, 16, 18, 15, 15, 17, 15, 15, 15, 16, 16, 15, 15, 16, 15, 16, 16, 16, 18, 17, 16, 14, 16, 15, 17, 14, 17, 16, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 478 40 [16, 16, 16, 18, 16, 16, 16, 14, 16, 16, 15, 15, 16, 15, 15, 17, 17, 14, 16, 15, 15, 15, 18, 16, 17, 14, 15, 16, 16, 15, 16, 15, 19, 14, 17, 14, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 478 80 [16, 14, 17, 18, 17, 17, 16, 16, 17, 14, 19, 15, 16, 15, 15, 16, 16, 15, 15, 15, 16, 16, 19, 16, 15, 17, 16, 17, 16, 16, 14, 16, 15, 16, 18, 13, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 478 120 [15, 15, 14, 17, 16, 19, 16, 14, 16, 14, 15, 17, 16, 16, 15, 17, 15, 17, 15, 15, 19, 15, 16, 17, 16, 15, 15, 17, 17, 17, 14, 15, 16, 17, 15, 17, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 478 160 [14, 15, 17, 16, 15, 16, 16, 18, 17, 16, 17, 16, 16, 15, 20, 14, 14, 18, 14, 15, 17, 16, 15, 16, 19, 15, 16, 18, 15, 15, 14, 14, 15, 15, 15, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 478 200 [15, 16, 15, 17, 15, 15, 15, 17, 16, 18, 15, 16, 16, 17, 16, 19, 15, 21, 18, 16, 16, 17, 14, 16, 15, 17, 18, 16, 15, 17, 14, 16, 14, 14, 15, 16, 15, 15, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 478 240 [15, 18, 16, 15, 16, 17, 15, 16, 16, 16, 16, 16, 15, 17, 15, 16, 18, 15, 15, 16, 15, 17, 16, 16, 14, 18, 15, 14, 17, 15, 16, 18, 16, 16, 16, 17, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 478 280 [15, 15, 15, 15, 17, 15, 16, 15, 14, 14, 17, 15, 17, 17, 15, 16, 16, 17, 16, 15, 13, 18, 19, 16, 15, 16, 16, 16, 17, 21, 13, 16, 13, 15, 19, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 478 320 [15, 14, 14, 17, 16, 17, 15, 15, 14, 15, 16, 16, 17, 14, 15, 14, 15, 15, 14, 16, 16, 14, 17, 18, 16, 17, 16, 15, 15, 14, 15, 15, 15, 15, 15, 14, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 478 360 [18, 15, 15, 16, 17, 17, 15, 16, 16, 16, 15, 21, 15, 15, 14, 17, 18, 16, 15, 15, 15, 17, 18, 20, 17, 15, 15, 17, 17, 16, 23, 16, 16, 15, 17, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 478 400 [16, 15, 16, 16, 15, 14, 18, 15, 14, 18, 15, 16, 16, 16, 16, 14, 15, 18, 18, 15, 14, 14, 15, 17, 17, 14, 16, 14, 15, 14, 16, 15, 15, 16, 16, 18, 15, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 479
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 478 440 [18, 16, 15, 17, 15, 19, 14, 15, 17, 15, 14, 15, 17, 16, 18, 15, 17, 13, 18, 15, 18, 15, 15, 15, 17, 15, 16, 17, 15, 16, 17, 16, 16, 16, 16, 16, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 479
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 0 [17, 14, 16, 14, 14, 16, 16, 15, 19, 17, 18, 14, 15, 16, 18, 16, 15, 15, 15, 15, 17, 15, 16, 16, 15, 16, 16, 16, 15, 17, 14, 15, 15, 15, 17, 19, 19, 15, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 40 [15, 16, 15, 15, 17, 15, 15, 16, 15, 14, 14, 17, 19, 17, 15, 18, 18, 15, 15, 18, 15, 15, 16, 18, 14, 14, 18, 15, 16, 16, 16, 17, 15, 14, 18, 15, 15, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 80 [16, 15, 16, 15, 17, 14, 18, 16, 15, 15, 16, 15, 14, 18, 16, 16, 17, 17, 16, 16, 13, 15, 16, 14, 19, 16, 15, 16, 15, 16, 19, 15, 16, 17, 17, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 120 [17, 16, 17, 18, 15, 15, 17, 16, 15, 15, 18, 19, 18, 15, 20, 14, 17, 16, 14, 18, 15, 14, 15, 16, 16, 16, 16, 16, 17, 15, 15, 16, 15, 15, 15, 16, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 160 [16, 14, 15, 18, 13, 15, 18, 14, 15, 16, 15, 14, 15, 18, 19, 16, 16, 14, 16, 16, 16, 16, 15, 15, 15, 16, 14, 15, 18, 15, 15, 19, 16, 16, 15, 16, 16, 20, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 200 [16, 15, 15, 16, 16, 14, 16, 18, 16, 17, 15, 15, 14, 14, 15, 16, 15, 14, 16, 18, 17, 16, 14, 14, 17, 15, 15, 16, 15, 15, 16, 15, 17, 15, 15, 15, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 240 [17, 17, 17, 17, 18, 16, 17, 15, 15, 18, 16, 17, 18, 15, 15, 15, 16, 15, 16, 15, 15, 16, 15, 15, 16, 14, 15, 17, 15, 15, 15, 16, 15, 17, 15, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 280 [18, 18, 15, 17, 16, 16, 16, 14, 19, 15, 16, 15, 16, 15, 15, 16, 16, 16, 18, 16, 16, 16, 14, 17, 16, 16, 17, 19, 15, 15, 18, 17, 18, 15, 16, 15, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 320 [18, 14, 17, 19, 15, 18, 17, 15, 16, 16, 16, 17, 15, 15, 14, 14, 13, 16, 15, 17, 18, 15, 16, 15, 16, 15, 15, 14, 16, 17, 14, 15, 16, 15, 15, 17, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 360 [17, 18, 16, 15, 16, 14, 18, 15, 16, 16, 15, 16, 15, 15, 18, 15, 17, 15, 15, 15, 16, 17, 13, 19, 16, 19, 15, 19, 19, 16, 15, 16, 16, 15, 18, 15, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 400 [15, 15, 17, 19, 16, 16, 16, 18, 13, 14, 16, 15, 16, 16, 16, 15, 13, 17, 16, 17, 15, 15, 16, 14, 16, 17, 14, 17, 15, 17, 16, 17, 15, 19, 16, 17, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 479 440 [17, 15, 15, 15, 16, 15, 15, 15, 17, 13, 15, 15, 17, 18, 14, 16, 16, 14, 14, 15, 17, 14, 15, 16, 15, 16, 15, 18, 19, 16, 16, 15, 17, 17, 18, 15, 18, 14, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 480
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 0 [17, 17, 17, 17, 18, 17, 15, 14, 15, 15, 15, 16, 17, 15, 16, 18, 16, 14, 15, 15, 15, 17, 15, 17, 18, 17, 15, 14, 15, 14, 16, 15, 15, 15, 14, 14, 16, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 40 [20, 16, 15, 15, 16, 17, 14, 16, 17, 15, 15, 15, 18, 16, 16, 16, 16, 15, 16, 17, 17, 16, 18, 18, 19, 16, 17, 17, 16, 15, 15, 14, 15, 15, 15, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 80 [17, 17, 15, 15, 16, 17, 16, 15, 15, 16, 16, 15, 16, 15, 16, 15, 16, 15, 15, 15, 14, 15, 16, 16, 16, 15, 15, 17, 16, 18, 19, 16, 16, 16, 14, 16, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 120 [16, 15, 18, 17, 16, 15, 16, 17, 16, 14, 15, 17, 15, 16, 16, 17, 15, 15, 16, 17, 15, 16, 15, 16, 17, 17, 15, 18, 16, 15, 15, 14, 15, 16, 17, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 160 [14, 14, 16, 16, 16, 16, 15, 15, 17, 17, 15, 16, 13, 15, 16, 17, 14, 17, 16, 17, 16, 18, 16, 16, 15, 16, 17, 23, 17, 16, 16, 16, 18, 15, 14, 18, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 200 [14, 17, 16, 16, 17, 16, 17, 17, 17, 15, 22, 14, 15, 16, 15, 17, 14, 14, 14, 17, 15, 18, 15, 19, 15, 15, 16, 15, 15, 16, 16, 17, 16, 16, 15, 16, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 240 [16, 16, 19, 16, 16, 14, 17, 16, 16, 15, 16, 15, 16, 16, 15, 15, 19, 15, 16, 15, 15, 15, 17, 16, 17, 16, 14, 16, 16, 15, 14, 15, 15, 15, 14, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 280 [16, 14, 15, 14, 16, 16, 17, 16, 16, 16, 16, 15, 17, 16, 16, 16, 17, 15, 15, 15, 14, 16, 16, 20, 15, 16, 14, 15, 15, 17, 16, 17, 16, 15, 19, 16, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 320 [16, 14, 14, 14, 15, 16, 18, 14, 15, 16, 17, 16, 16, 16, 15, 15, 17, 18, 16, 15, 17, 16, 17, 15, 16, 16, 13, 16, 17, 16, 15, 20, 15, 17, 16, 16, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 360 [16, 15, 16, 16, 17, 17, 14, 15, 16, 17, 16, 19, 17, 16, 18, 17, 14, 15, 17, 17, 17, 15, 16, 16, 15, 16, 14, 16, 16, 17, 16, 17, 15, 16, 15, 14, 16, 18, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 400 [16, 14, 15, 15, 13, 16, 16, 16, 16, 16, 15, 15, 17, 16, 15, 17, 16, 16, 16, 15, 16, 17, 16, 17, 15, 16, 15, 15, 16, 15, 16, 19, 15, 17, 15, 16, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 480 440 [18, 16, 15, 14, 16, 18, 16, 15, 18, 14, 17, 16, 16, 15, 15, 16, 14, 16, 17, 19, 15, 15, 16, 16, 16, 16, 16, 14, 16, 15, 14, 17, 15, 15, 16, 19, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 481
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 480 480 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 481
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 0 [21, 15, 17, 17, 17, 15, 17, 21, 15, 19, 14, 18, 19, 17, 16, 14, 17, 17, 16, 15, 18, 15, 18, 16, 18, 15, 15, 16, 15, 17, 19, 19, 15, 15, 16, 15, 17, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 40 [15, 16, 19, 15, 17, 17, 17, 17, 18, 16, 17, 16, 15, 15, 16, 15, 15, 17, 16, 15, 16, 14, 15, 16, 15, 15, 16, 16, 16, 14, 15, 16, 15, 15, 16, 17, 17, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 80 [15, 16, 17, 15, 16, 15, 16, 14, 17, 15, 16, 16, 16, 15, 14, 15, 15, 19, 15, 16, 15, 16, 17, 15, 15, 16, 14, 16, 17, 18, 16, 14, 15, 16, 14, 17, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 120 [15, 15, 16, 15, 17, 16, 15, 16, 16, 16, 16, 14, 14, 16, 15, 16, 17, 15, 15, 16, 17, 15, 18, 17, 16, 14, 15, 15, 17, 16, 15, 15, 18, 16, 16, 16, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 160 [14, 15, 14, 16, 16, 14, 16, 15, 15, 15, 15, 16, 17, 13, 17, 14, 17, 16, 17, 14, 21, 16, 17, 14, 15, 16, 16, 16, 15, 16, 16, 16, 17, 16, 14, 15, 19, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 200 [16, 15, 15, 16, 15, 15, 14, 16, 15, 13, 16, 15, 14, 16, 17, 16, 15, 16, 16, 15, 15, 15, 15, 14, 16, 15, 16, 15, 19, 15, 14, 15, 18, 17, 16, 15, 14, 16, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 240 [15, 14, 19, 16, 14, 15, 16, 16, 16, 15, 16, 20, 16, 16, 14, 14, 18, 16, 18, 16, 15, 15, 15, 15, 15, 17, 18, 15, 16, 16, 15, 15, 18, 15, 16, 20, 16, 16, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 280 [16, 16, 16, 15, 16, 14, 17, 15, 15, 17, 16, 16, 17, 14, 15, 16, 15, 16, 17, 15, 17, 14, 16, 16, 15, 16, 17, 17, 17, 15, 14, 15, 16, 15, 17, 16, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 320 [15, 18, 15, 18, 15, 16, 14, 16, 17, 16, 17, 15, 15, 15, 15, 16, 17, 15, 14, 17, 17, 18, 15, 18, 15, 16, 16, 17, 16, 15, 17, 15, 18, 16, 15, 17, 17, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 360 [18, 15, 16, 15, 18, 15, 14, 16, 17, 15, 16, 16, 15, 17, 14, 17, 15, 14, 19, 16, 15, 15, 16, 16, 16, 15, 15, 17, 17, 15, 15, 17, 14, 14, 14, 15, 20, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 400 [17, 16, 15, 14, 16, 16, 16, 17, 15, 15, 16, 15, 15, 19, 15, 20, 14, 14, 17, 15, 16, 15, 17, 14, 15, 15, 17, 19, 16, 15, 16, 16, 17, 16, 15, 14, 19, 13, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 481 440 [17, 16, 16, 15, 16, 15, 15, 17, 15, 18, 19, 15, 18, 15, 14, 16, 16, 15, 18, 14, 15, 20, 14, 19, 15, 15, 15, 15, 16, 15, 16, 15, 15, 17, 19, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 482
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 481 480 [13, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 482
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 0 [17, 17, 15, 15, 15, 15, 15, 16, 18, 15, 16, 15, 17, 15, 15, 17, 18, 14, 16, 17, 16, 18, 15, 16, 16, 15, 16, 16, 16, 14, 16, 16, 16, 17, 16, 18, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 40 [16, 17, 16, 15, 17, 16, 15, 18, 16, 14, 15, 16, 17, 18, 15, 15, 17, 18, 15, 15, 14, 15, 15, 15, 16, 16, 14, 20, 17, 18, 18, 16, 15, 13, 15, 17, 15, 20, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 80 [15, 16, 16, 16, 15, 15, 17, 15, 17, 17, 15, 15, 15, 15, 18, 17, 16, 20, 16, 17, 14, 15, 17, 16, 17, 16, 15, 16, 16, 16, 19, 15, 15, 17, 20, 15, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 120 [16, 16, 15, 17, 18, 16, 14, 15, 17, 15, 17, 15, 17, 16, 14, 17, 15, 18, 15, 18, 16, 19, 16, 15, 16, 17, 16, 15, 15, 15, 16, 16, 16, 17, 15, 16, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 160 [17, 15, 15, 17, 15, 17, 16, 16, 15, 19, 17, 15, 18, 17, 15, 15, 16, 17, 14, 15, 16, 15, 17, 16, 16, 16, 15, 18, 15, 19, 15, 15, 17, 16, 15, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 200 [15, 20, 17, 18, 19, 14, 14, 15, 17, 17, 19, 17, 14, 21, 16, 15, 16, 17, 17, 16, 14, 17, 19, 15, 17, 16, 18, 15, 15, 15, 17, 19, 14, 16, 16, 15, 15, 17, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 240 [17, 17, 15, 16, 16, 15, 15, 14, 17, 15, 17, 15, 16, 17, 16, 14, 14, 16, 16, 14, 18, 15, 15, 16, 16, 15, 16, 16, 17, 17, 16, 14, 17, 15, 16, 16, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 280 [15, 17, 17, 15, 16, 15, 15, 16, 15, 14, 16, 16, 16, 14, 17, 15, 16, 16, 17, 14, 14, 14, 15, 15, 17, 13, 15, 17, 15, 15, 15, 16, 17, 17, 15, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 320 [16, 17, 16, 18, 16, 20, 14, 15, 17, 15, 16, 19, 17, 19, 14, 16, 16, 14, 15, 19, 19, 16, 15, 16, 15, 15, 16, 15, 17, 15, 19, 16, 16, 15, 14, 14, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 360 [16, 16, 18, 16, 15, 15, 15, 15, 15, 16, 17, 17, 15, 16, 17, 16, 16, 15, 16, 16, 15, 16, 15, 15, 15, 15, 15, 15, 17, 15, 15, 16, 16, 16, 17, 15, 17, 18, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 400 [14, 16, 15, 15, 17, 14, 16, 16, 16, 17, 15, 17, 15, 15, 19, 15, 14, 16, 17, 17, 15, 13, 16, 14, 16, 16, 18, 15, 14, 15, 17, 19, 16, 15, 17, 18, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 482 440 [15, 15, 14, 16, 16, 15, 17, 16, 16, 14, 14, 15, 16, 20, 17, 18, 15, 16, 15, 18, 16, 16, 17, 16, 15, 16, 15, 15, 17, 16, 17, 16, 15, 15, 16, 17, 14, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 483
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 482 480 [15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
