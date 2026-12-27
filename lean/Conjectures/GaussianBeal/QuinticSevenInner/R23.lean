import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL23 : List Nat := [436, 437, 438, 439, 440, 441, 442, 443, 444, 445]

set_option maxHeartbeats 0 in
theorem rowsOK23 : ∀ t ∈ rowsL23, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 436
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 436 0 [17, 15, 15, 16, 16, 16, 16, 19, 18, 16, 16, 15, 14, 16, 16, 14, 16, 14, 15, 15, 16, 15, 14, 17, 15, 18, 15, 20, 17, 15, 14, 17, 16, 15, 15, 16, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 436 40 [16, 16, 15, 17, 17, 14, 16, 15, 15, 16, 16, 18, 16, 17, 17, 17, 17, 14, 15, 15, 15, 15, 15, 17, 16, 15, 16, 14, 15, 20, 18, 18, 15, 15, 16, 15, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 436 80 [16, 16, 16, 15, 16, 16, 16, 16, 18, 14, 15, 14, 14, 16, 16, 13, 19, 16, 15, 16, 14, 18, 16, 15, 16, 15, 14, 19, 16, 15, 17, 14, 15, 17, 18, 15, 19, 17, 13, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 436 120 [16, 14, 17, 16, 17, 17, 14, 17, 17, 15, 17, 16, 16, 15, 16, 15, 15, 15, 14, 15, 17, 15, 17, 17, 14, 16, 17, 15, 16, 16, 14, 16, 14, 16, 15, 17, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 436 160 [16, 15, 16, 16, 15, 15, 16, 16, 18, 14, 16, 14, 15, 17, 17, 16, 16, 16, 20, 18, 15, 16, 15, 15, 15, 18, 15, 15, 15, 16, 16, 18, 15, 16, 15, 17, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 436 200 [16, 18, 15, 19, 14, 17, 15, 16, 17, 15, 17, 14, 16, 15, 14, 16, 13, 15, 17, 15, 15, 18, 16, 17, 20, 17, 15, 17, 15, 19, 17, 16, 14, 15, 16, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 436 240 [16, 16, 16, 17, 18, 16, 16, 15, 15, 18, 17, 17, 17, 17, 16, 16, 15, 15, 15, 18, 16, 17, 15, 15, 15, 16, 16, 16, 16, 17, 15, 15, 16, 15, 15, 17, 19, 14, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 436 280 [16, 15, 16, 14, 15, 17, 15, 16, 16, 14, 15, 16, 16, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 17, 20, 16, 15, 15, 14, 16, 16, 17, 17, 18, 16, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 436 320 [16, 14, 16, 16, 14, 16, 15, 17, 15, 17, 16, 16, 13, 19, 17, 13, 16, 15, 15, 18, 15, 16, 14, 16, 15, 15, 16, 16, 16, 16, 15, 17, 17, 14, 15, 15, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 436 360 [15, 17, 16, 15, 18, 17, 19, 16, 16, 17, 15, 16, 16, 18, 17, 18, 18, 17, 15, 16, 14, 15, 15, 16, 16, 15, 15, 15, 15, 16, 15, 17, 15, 16, 15, 17, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 437
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 436 400 [18, 15, 15, 16, 15, 16, 15, 16, 16, 18, 15, 14, 15, 16, 15, 15, 13, 17, 14, 17, 16, 14, 15, 14, 15, 19, 16, 16, 15, 16, 15, 14, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 437
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 437 0 [19, 15, 14, 16, 15, 16, 15, 18, 15, 16, 17, 15, 15, 16, 15, 14, 19, 16, 16, 15, 15, 18, 15, 18, 20, 16, 16, 18, 17, 15, 17, 16, 17, 15, 15, 16, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 437 40 [16, 16, 17, 16, 16, 16, 17, 16, 17, 17, 15, 15, 16, 16, 16, 15, 15, 15, 18, 15, 15, 15, 15, 18, 17, 14, 16, 17, 15, 15, 20, 17, 17, 16, 17, 15, 15, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 437 80 [15, 16, 15, 17, 16, 16, 15, 15, 17, 17, 15, 16, 17, 14, 16, 17, 15, 15, 15, 18, 15, 16, 15, 16, 16, 15, 17, 20, 16, 17, 19, 18, 18, 18, 16, 15, 17, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 437 120 [15, 17, 15, 16, 15, 17, 16, 16, 15, 14, 14, 16, 17, 17, 17, 16, 14, 16, 16, 15, 19, 16, 16, 16, 14, 15, 16, 16, 15, 16, 16, 15, 15, 17, 14, 15, 16, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 437 160 [14, 15, 19, 15, 15, 17, 15, 14, 16, 16, 16, 16, 16, 16, 17, 14, 16, 21, 15, 13, 20, 17, 16, 18, 15, 16, 17, 15, 15, 17, 14, 14, 15, 22, 16, 18, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 437 200 [16, 16, 17, 17, 16, 14, 15, 16, 16, 17, 16, 15, 16, 15, 16, 14, 16, 19, 17, 20, 17, 15, 16, 17, 16, 15, 15, 15, 15, 15, 18, 16, 17, 17, 16, 19, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 437 240 [15, 16, 15, 15, 14, 16, 15, 16, 13, 15, 15, 15, 17, 18, 16, 16, 15, 18, 15, 16, 14, 15, 15, 15, 19, 17, 17, 16, 14, 16, 16, 16, 19, 15, 17, 15, 13, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 437 280 [17, 16, 14, 16, 15, 17, 15, 16, 17, 17, 18, 17, 16, 14, 15, 15, 16, 15, 15, 18, 15, 14, 15, 15, 14, 15, 16, 15, 18, 14, 15, 16, 18, 17, 16, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 437 320 [16, 15, 15, 17, 17, 16, 18, 14, 15, 16, 18, 16, 15, 16, 16, 14, 15, 15, 15, 15, 16, 18, 15, 16, 16, 16, 17, 17, 16, 15, 19, 18, 15, 15, 16, 16, 15, 20, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 437 360 [14, 15, 15, 17, 15, 15, 15, 15, 15, 16, 15, 16, 16, 20, 15, 16, 14, 16, 16, 14, 17, 15, 16, 15, 16, 15, 17, 16, 14, 15, 16, 16, 20, 16, 17, 15, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 438
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 437 400 [16, 15, 17, 17, 16, 15, 15, 15, 16, 16, 14, 17, 15, 15, 17, 16, 18, 15, 16, 14, 16, 16, 16, 20, 19, 15, 17, 17, 16, 15, 15, 15, 16, 15, 16, 14, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 438
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 438 0 [21, 15, 15, 15, 15, 16, 14, 16, 15, 16, 15, 16, 17, 15, 15, 17, 15, 16, 15, 16, 15, 15, 18, 15, 17, 16, 18, 15, 16, 19, 16, 17, 16, 15, 15, 15, 15, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 438 40 [15, 15, 16, 15, 16, 16, 14, 15, 17, 18, 15, 15, 14, 16, 16, 14, 15, 16, 15, 14, 16, 16, 18, 14, 18, 16, 15, 14, 17, 15, 16, 16, 14, 17, 15, 17, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 438 80 [19, 16, 15, 15, 16, 19, 16, 19, 16, 15, 19, 17, 18, 17, 16, 15, 16, 16, 17, 15, 19, 17, 17, 16, 16, 15, 15, 14, 18, 18, 17, 16, 16, 14, 15, 15, 15, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 438 120 [15, 15, 16, 18, 15, 16, 17, 16, 16, 15, 16, 18, 16, 16, 16, 15, 15, 14, 16, 13, 15, 18, 17, 15, 17, 16, 17, 14, 16, 16, 15, 16, 15, 16, 16, 15, 18, 18, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 438 160 [15, 16, 14, 18, 16, 15, 14, 16, 17, 16, 17, 15, 20, 18, 15, 16, 17, 15, 15, 16, 16, 15, 16, 14, 16, 17, 17, 15, 14, 14, 16, 15, 15, 15, 15, 16, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 438 200 [19, 16, 16, 14, 17, 17, 14, 17, 13, 16, 15, 15, 17, 16, 15, 17, 16, 15, 15, 15, 18, 17, 16, 16, 16, 17, 16, 15, 15, 16, 18, 15, 16, 14, 15, 15, 18, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 438 240 [15, 15, 15, 18, 15, 15, 16, 17, 15, 16, 14, 15, 16, 16, 15, 15, 17, 16, 19, 15, 17, 16, 15, 16, 19, 14, 15, 16, 18, 16, 17, 18, 15, 17, 17, 19, 20, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 438 280 [15, 17, 15, 17, 15, 16, 16, 17, 16, 17, 14, 18, 17, 17, 17, 16, 15, 15, 14, 15, 16, 15, 16, 16, 15, 14, 15, 16, 14, 15, 14, 14, 16, 16, 15, 17, 14, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 438 320 [16, 16, 16, 15, 16, 18, 15, 15, 15, 16, 15, 17, 16, 17, 17, 19, 16, 17, 13, 18, 16, 18, 15, 16, 17, 18, 16, 19, 15, 15, 15, 15, 16, 16, 16, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 438 360 [15, 14, 16, 14, 17, 16, 16, 16, 17, 16, 16, 14, 18, 18, 18, 16, 16, 15, 15, 15, 16, 16, 18, 15, 15, 17, 17, 16, 17, 18, 16, 15, 15, 14, 21, 16, 15, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 439
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 438 400 [16, 18, 18, 19, 17, 16, 16, 15, 15, 14, 16, 17, 16, 17, 16, 16, 14, 17, 16, 18, 16, 13, 16, 15, 17, 16, 15, 17, 16, 16, 16, 15, 17, 16, 16, 17, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 439
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 439 0 [16, 16, 18, 16, 16, 16, 15, 15, 15, 14, 18, 15, 16, 16, 14, 17, 14, 16, 16, 15, 15, 15, 17, 15, 15, 15, 15, 17, 17, 15, 16, 16, 16, 16, 16, 15, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 439 40 [16, 17, 15, 15, 14, 15, 17, 16, 17, 18, 20, 16, 17, 15, 16, 14, 16, 17, 17, 16, 15, 15, 17, 18, 16, 17, 15, 19, 16, 18, 17, 16, 16, 17, 18, 14, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 439 80 [18, 15, 15, 15, 16, 16, 20, 15, 14, 16, 19, 19, 15, 15, 17, 15, 15, 16, 17, 16, 15, 16, 15, 16, 17, 14, 15, 19, 16, 16, 16, 17, 15, 15, 15, 14, 14, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 439 120 [15, 17, 19, 17, 16, 15, 15, 18, 15, 15, 18, 16, 16, 18, 15, 15, 14, 16, 14, 15, 15, 17, 16, 17, 16, 16, 16, 16, 16, 15, 15, 16, 17, 16, 17, 16, 13, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 439 160 [17, 14, 17, 16, 16, 18, 15, 16, 16, 16, 15, 17, 15, 14, 15, 15, 14, 14, 22, 15, 18, 14, 15, 16, 17, 16, 16, 15, 16, 15, 15, 17, 14, 15, 15, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 439 200 [16, 16, 19, 16, 15, 18, 18, 16, 16, 17, 15, 17, 17, 15, 15, 16, 17, 15, 16, 18, 16, 15, 16, 16, 18, 16, 16, 14, 13, 18, 15, 16, 17, 15, 16, 15, 15, 19, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 439 240 [15, 20, 14, 16, 14, 18, 15, 16, 15, 15, 14, 16, 17, 15, 18, 16, 17, 16, 16, 17, 17, 15, 15, 15, 16, 16, 15, 16, 16, 16, 16, 14, 16, 14, 15, 15, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 439 280 [16, 18, 18, 16, 16, 17, 16, 14, 15, 15, 16, 15, 15, 15, 15, 15, 16, 17, 15, 18, 15, 16, 17, 17, 16, 14, 14, 15, 15, 15, 15, 14, 16, 16, 15, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 439 320 [15, 15, 15, 16, 19, 16, 17, 15, 17, 17, 16, 14, 16, 15, 15, 16, 16, 16, 17, 18, 15, 15, 18, 16, 17, 15, 15, 18, 15, 14, 14, 15, 15, 16, 17, 16, 14, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 439 360 [15, 15, 19, 17, 14, 17, 14, 17, 19, 15, 15, 16, 14, 15, 16, 17, 18, 15, 16, 15, 15, 16, 16, 16, 15, 15, 19, 16, 17, 18, 16, 16, 17, 17, 17, 14, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 439 400 [14, 16, 16, 16, 18, 16, 18, 16, 17, 18, 14, 15, 16, 14, 15, 15, 16, 15, 14, 16, 15, 18, 18, 15, 15, 16, 16, 14, 16, 14, 17, 17, 15, 15, 15, 15, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 440
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 440 0 [17, 18, 15, 15, 16, 15, 16, 18, 16, 15, 15, 17, 15, 16, 14, 17, 14, 14, 16, 14, 15, 16, 15, 15, 19, 15, 15, 15, 15, 16, 16, 17, 14, 15, 16, 16, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 440 40 [15, 15, 17, 17, 15, 17, 16, 15, 15, 15, 17, 15, 22, 18, 14, 15, 14, 17, 15, 18, 15, 19, 15, 15, 15, 15, 18, 15, 16, 17, 17, 16, 17, 16, 14, 14, 16, 13, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 440 80 [15, 14, 15, 18, 15, 15, 15, 16, 16, 15, 15, 15, 17, 16, 16, 16, 15, 15, 17, 14, 14, 15, 16, 16, 16, 15, 15, 15, 14, 14, 17, 16, 15, 14, 16, 16, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 440 120 [16, 16, 16, 16, 19, 16, 16, 14, 15, 17, 16, 15, 14, 15, 17, 14, 14, 15, 17, 16, 19, 16, 17, 16, 18, 15, 16, 16, 15, 17, 15, 17, 16, 18, 14, 14, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 440 160 [15, 16, 16, 15, 16, 17, 14, 15, 15, 16, 14, 15, 17, 15, 16, 16, 15, 15, 14, 15, 17, 16, 14, 19, 15, 15, 18, 17, 15, 16, 15, 15, 15, 16, 15, 18, 15, 13, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 440 200 [16, 15, 21, 16, 16, 15, 15, 14, 16, 15, 17, 14, 15, 16, 16, 16, 16, 16, 15, 14, 15, 15, 15, 15, 16, 16, 17, 16, 16, 15, 14, 16, 21, 16, 16, 17, 17, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 440 240 [17, 16, 17, 14, 16, 20, 19, 15, 15, 16, 16, 16, 16, 16, 17, 16, 17, 18, 16, 15, 14, 16, 15, 15, 15, 14, 16, 15, 16, 15, 17, 15, 15, 15, 16, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 440 280 [19, 14, 16, 15, 15, 16, 15, 16, 16, 14, 15, 16, 14, 15, 15, 15, 18, 16, 18, 15, 14, 17, 16, 16, 15, 17, 16, 15, 17, 16, 16, 15, 15, 17, 16, 17, 16, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 440 320 [16, 15, 16, 16, 17, 16, 20, 15, 18, 15, 18, 15, 16, 14, 15, 16, 16, 14, 14, 18, 16, 15, 14, 16, 14, 14, 15, 18, 17, 15, 16, 16, 14, 16, 16, 14, 17, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 440 360 [15, 15, 14, 16, 15, 15, 16, 16, 15, 16, 16, 16, 16, 15, 16, 16, 17, 15, 18, 15, 15, 16, 14, 18, 18, 16, 15, 19, 16, 16, 15, 14, 17, 15, 14, 14, 18, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 440 400 [15, 17, 16, 17, 17, 16, 16, 16, 17, 20, 19, 15, 15, 14, 17, 16, 16, 17, 16, 16, 15, 15, 15, 16, 16, 17, 14, 17, 17, 16, 16, 16, 14, 17, 17, 17, 18, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 441
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 440 440 [21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 441
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 441 0 [16, 17, 15, 16, 16, 14, 15, 16, 16, 15, 15, 17, 14, 16, 16, 18, 14, 14, 18, 16, 16, 20, 17, 15, 15, 13, 15, 16, 15, 16, 16, 16, 15, 18, 15, 15, 19, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 441 40 [14, 16, 17, 15, 18, 15, 15, 17, 14, 17, 16, 16, 17, 15, 17, 16, 15, 16, 15, 15, 17, 15, 17, 18, 17, 16, 19, 17, 16, 17, 15, 16, 17, 14, 17, 16, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 441 80 [17, 17, 15, 15, 18, 16, 16, 15, 16, 16, 16, 16, 15, 16, 15, 16, 16, 16, 16, 15, 15, 16, 17, 15, 15, 18, 16, 15, 16, 13, 14, 18, 17, 19, 17, 17, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 441 120 [15, 15, 15, 18, 16, 15, 17, 16, 16, 17, 14, 15, 15, 15, 19, 14, 16, 15, 14, 17, 16, 15, 17, 17, 16, 16, 15, 17, 15, 15, 15, 18, 15, 15, 17, 15, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 441 160 [14, 15, 15, 15, 14, 18, 15, 14, 15, 16, 15, 15, 17, 15, 18, 17, 17, 15, 15, 16, 16, 16, 16, 17, 15, 16, 16, 16, 17, 15, 17, 16, 16, 17, 15, 14, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 441 200 [16, 15, 16, 15, 15, 14, 14, 15, 14, 16, 15, 15, 17, 16, 15, 16, 16, 16, 17, 14, 16, 16, 17, 15, 16, 15, 19, 16, 15, 16, 16, 14, 18, 16, 16, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 441 240 [16, 15, 15, 16, 17, 18, 17, 16, 16, 15, 17, 17, 16, 16, 19, 15, 15, 15, 16, 14, 19, 17, 17, 15, 16, 15, 15, 16, 15, 14, 16, 15, 14, 15, 15, 14, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 441 280 [19, 15, 17, 13, 15, 15, 16, 15, 16, 15, 16, 16, 17, 16, 17, 17, 15, 15, 17, 16, 15, 16, 14, 16, 16, 16, 16, 17, 15, 16, 18, 16, 16, 15, 15, 14, 17, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 441 320 [15, 17, 18, 16, 15, 19, 15, 16, 14, 17, 13, 15, 15, 14, 17, 18, 15, 15, 16, 17, 17, 14, 14, 15, 13, 16, 16, 15, 15, 15, 15, 16, 17, 15, 14, 19, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 441 360 [15, 14, 16, 16, 16, 16, 16, 16, 15, 18, 17, 15, 15, 16, 16, 18, 14, 17, 15, 16, 17, 14, 16, 16, 16, 16, 17, 16, 17, 15, 15, 15, 15, 16, 17, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 441 400 [15, 16, 15, 14, 16, 15, 15, 15, 15, 16, 16, 15, 15, 17, 15, 14, 17, 17, 15, 19, 18, 15, 16, 15, 15, 14, 17, 16, 17, 17, 16, 15, 16, 16, 17, 15, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 442
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 441 440 [16, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 442
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 442 0 [16, 15, 15, 16, 15, 17, 15, 16, 16, 17, 18, 14, 16, 17, 17, 17, 15, 16, 17, 15, 15, 16, 16, 17, 15, 15, 13, 15, 16, 15, 15, 16, 15, 15, 16, 14, 17, 15, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 442 40 [15, 16, 15, 16, 18, 15, 15, 16, 16, 16, 17, 15, 16, 14, 17, 15, 17, 16, 18, 14, 14, 18, 17, 16, 17, 16, 17, 18, 19, 15, 18, 19, 13, 15, 19, 14, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 442 80 [14, 16, 15, 17, 16, 15, 15, 15, 15, 16, 15, 16, 15, 15, 14, 16, 16, 15, 15, 16, 17, 15, 17, 14, 21, 16, 17, 18, 16, 18, 15, 15, 16, 18, 16, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 442 120 [15, 18, 17, 16, 14, 15, 15, 16, 19, 16, 15, 17, 14, 15, 17, 15, 16, 18, 15, 15, 16, 15, 17, 15, 15, 16, 15, 17, 15, 13, 15, 14, 14, 16, 15, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 442 160 [17, 17, 16, 17, 16, 15, 15, 16, 15, 17, 16, 15, 16, 14, 15, 15, 16, 16, 16, 15, 16, 14, 14, 16, 14, 15, 17, 19, 16, 16, 16, 15, 15, 16, 15, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 442 200 [16, 16, 15, 16, 15, 16, 15, 15, 15, 16, 16, 15, 16, 15, 16, 15, 15, 15, 14, 14, 16, 15, 15, 17, 15, 14, 15, 15, 18, 18, 18, 17, 15, 16, 16, 17, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 442 240 [16, 19, 17, 15, 16, 15, 14, 17, 16, 16, 16, 16, 15, 16, 18, 15, 15, 15, 15, 17, 16, 14, 17, 15, 15, 16, 18, 16, 15, 14, 16, 16, 15, 15, 15, 15, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 442 280 [14, 15, 15, 15, 16, 15, 15, 15, 17, 17, 18, 15, 16, 16, 17, 15, 16, 17, 15, 16, 17, 17, 20, 16, 16, 15, 17, 14, 16, 16, 15, 14, 16, 14, 17, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 442 320 [15, 15, 14, 15, 15, 16, 16, 16, 15, 16, 15, 13, 15, 15, 16, 16, 16, 15, 15, 16, 17, 15, 13, 16, 16, 17, 16, 16, 16, 16, 14, 17, 18, 16, 18, 17, 19, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 442 360 [15, 17, 20, 15, 15, 17, 16, 15, 14, 15, 17, 17, 17, 17, 15, 20, 15, 15, 16, 16, 14, 17, 14, 18, 16, 18, 17, 19, 16, 17, 14, 16, 15, 15, 16, 14, 15, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 442 400 [15, 15, 14, 15, 16, 15, 17, 16, 16, 16, 14, 15, 17, 16, 16, 19, 16, 16, 20, 14, 17, 15, 16, 14, 16, 15, 18, 17, 17, 16, 17, 15, 16, 17, 15, 15, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 443
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 442 440 [16, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 443
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 443 0 [14, 15, 14, 14, 18, 15, 17, 15, 16, 15, 14, 16, 14, 18, 15, 17, 17, 15, 16, 15, 17, 20, 20, 16, 15, 16, 16, 15, 15, 16, 17, 21, 16, 18, 17, 16, 16, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 443 40 [15, 15, 16, 17, 14, 17, 15, 18, 14, 14, 18, 15, 14, 19, 16, 15, 16, 16, 14, 15, 15, 14, 16, 21, 16, 16, 15, 16, 17, 15, 15, 17, 17, 17, 14, 17, 15, 20, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 443 80 [15, 16, 16, 15, 14, 17, 17, 15, 15, 16, 15, 15, 16, 16, 15, 17, 16, 16, 16, 16, 15, 16, 15, 17, 16, 20, 17, 16, 15, 18, 16, 16, 14, 14, 16, 15, 15, 17, 18, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 443 120 [15, 16, 16, 17, 16, 15, 16, 14, 15, 15, 17, 16, 15, 15, 18, 14, 17, 14, 17, 16, 17, 16, 16, 15, 17, 15, 16, 16, 15, 15, 15, 18, 15, 17, 18, 18, 14, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 443 160 [17, 15, 16, 15, 18, 18, 17, 16, 16, 15, 15, 15, 16, 16, 14, 15, 15, 17, 16, 15, 15, 16, 14, 15, 15, 15, 14, 14, 16, 16, 16, 15, 16, 16, 15, 14, 18, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 443 200 [17, 15, 15, 16, 16, 23, 17, 16, 18, 15, 14, 16, 17, 16, 16, 15, 17, 14, 17, 16, 16, 16, 17, 17, 17, 15, 16, 14, 16, 16, 19, 16, 15, 15, 15, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 443 240 [16, 16, 18, 15, 13, 17, 15, 17, 17, 14, 16, 16, 15, 18, 15, 17, 16, 18, 16, 15, 17, 15, 16, 16, 15, 18, 17, 17, 16, 16, 15, 16, 17, 16, 16, 18, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 443 280 [15, 15, 15, 20, 16, 15, 16, 17, 14, 17, 15, 14, 16, 14, 15, 16, 17, 17, 16, 15, 14, 15, 17, 15, 16, 13, 15, 16, 17, 16, 17, 18, 15, 18, 14, 15, 18, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 443 320 [16, 15, 15, 15, 14, 17, 15, 17, 16, 15, 16, 14, 16, 17, 19, 17, 19, 17, 15, 15, 16, 17, 15, 15, 18, 16, 16, 14, 18, 15, 16, 19, 16, 15, 16, 17, 14, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 443 360 [17, 15, 15, 16, 19, 15, 13, 14, 15, 14, 15, 15, 17, 16, 16, 14, 15, 18, 15, 16, 16, 17, 20, 17, 16, 15, 16, 16, 18, 15, 17, 16, 17, 17, 16, 16, 15, 19, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 443 400 [15, 15, 16, 15, 15, 16, 16, 16, 17, 16, 15, 20, 16, 16, 16, 15, 16, 17, 15, 14, 16, 16, 15, 16, 16, 16, 17, 14, 15, 14, 18, 16, 16, 16, 15, 16, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 444
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 443 440 [15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 444
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 444 0 [15, 17, 17, 15, 15, 16, 15, 16, 14, 15, 15, 14, 15, 15, 14, 14, 15, 18, 15, 18, 15, 16, 18, 14, 15, 16, 16, 16, 16, 16, 15, 17, 17, 17, 16, 16, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 444 40 [15, 20, 16, 14, 17, 14, 14, 15, 15, 13, 16, 18, 16, 15, 16, 16, 15, 16, 17, 16, 16, 16, 16, 19, 14, 17, 15, 17, 15, 15, 18, 16, 15, 14, 15, 17, 14, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 444 80 [15, 16, 17, 15, 15, 17, 15, 16, 15, 15, 15, 14, 14, 16, 15, 18, 16, 19, 16, 15, 16, 15, 14, 19, 15, 18, 15, 15, 16, 16, 16, 15, 15, 16, 15, 17, 17, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 444 120 [16, 16, 17, 16, 15, 18, 15, 15, 15, 17, 16, 15, 15, 16, 16, 15, 17, 13, 15, 16, 16, 16, 15, 15, 16, 16, 16, 15, 18, 16, 18, 16, 16, 16, 15, 15, 18, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 444 160 [16, 16, 17, 17, 17, 15, 16, 17, 15, 16, 16, 14, 16, 17, 19, 17, 17, 14, 16, 17, 15, 15, 15, 15, 16, 17, 14, 14, 16, 16, 15, 18, 15, 17, 14, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 444 200 [18, 16, 17, 16, 15, 17, 15, 16, 14, 15, 16, 17, 15, 16, 15, 15, 18, 17, 16, 17, 16, 15, 15, 16, 15, 16, 16, 17, 15, 16, 16, 16, 15, 14, 15, 15, 16, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 444 240 [16, 15, 16, 14, 14, 15, 16, 14, 15, 17, 14, 16, 15, 15, 14, 16, 16, 15, 18, 17, 14, 17, 15, 17, 14, 16, 16, 15, 17, 16, 15, 17, 15, 16, 16, 14, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 444 280 [17, 16, 14, 16, 18, 15, 16, 16, 17, 16, 15, 15, 16, 16, 15, 15, 16, 15, 16, 18, 19, 14, 16, 15, 17, 16, 16, 14, 16, 18, 19, 15, 15, 14, 16, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 444 320 [15, 15, 16, 16, 17, 15, 14, 15, 15, 16, 15, 19, 16, 15, 17, 16, 17, 16, 16, 16, 15, 16, 16, 15, 15, 16, 16, 15, 15, 17, 15, 16, 18, 16, 13, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 444 360 [15, 15, 18, 15, 16, 15, 15, 16, 14, 15, 15, 14, 15, 16, 16, 15, 16, 16, 16, 16, 16, 15, 15, 16, 17, 18, 21, 16, 16, 13, 17, 17, 15, 18, 15, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 444 400 [16, 18, 15, 15, 16, 18, 15, 15, 16, 17, 17, 16, 15, 14, 15, 15, 15, 14, 16, 15, 16, 17, 16, 17, 15, 16, 21, 16, 15, 18, 14, 16, 15, 16, 15, 15, 14, 19, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 445
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 444 440 [15, 16, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 445
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 445 0 [16, 15, 15, 16, 16, 17, 17, 15, 16, 15, 16, 15, 14, 18, 15, 16, 15, 18, 18, 15, 15, 17, 16, 16, 17, 15, 15, 15, 17, 15, 15, 17, 14, 17, 14, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 445 40 [15, 16, 15, 17, 16, 17, 16, 16, 16, 15, 15, 15, 15, 17, 15, 16, 13, 15, 15, 16, 18, 16, 15, 17, 14, 16, 16, 20, 16, 14, 17, 16, 14, 15, 16, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 445 80 [17, 15, 18, 14, 15, 15, 16, 15, 15, 17, 17, 14, 15, 15, 16, 15, 15, 16, 16, 17, 17, 16, 16, 14, 16, 16, 18, 15, 16, 15, 17, 15, 15, 15, 16, 14, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 445 120 [15, 14, 16, 14, 15, 16, 14, 14, 18, 14, 16, 15, 15, 17, 15, 15, 16, 16, 17, 16, 15, 13, 15, 17, 15, 16, 15, 19, 15, 16, 15, 15, 14, 16, 15, 18, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 445 160 [16, 16, 16, 15, 15, 17, 14, 15, 16, 15, 15, 15, 15, 18, 18, 15, 14, 17, 14, 15, 19, 16, 15, 17, 16, 15, 15, 14, 16, 16, 16, 15, 15, 16, 14, 15, 16, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 445 200 [17, 15, 14, 15, 16, 16, 21, 17, 16, 18, 15, 16, 17, 19, 13, 18, 16, 15, 19, 16, 16, 18, 16, 16, 16, 17, 16, 15, 16, 16, 15, 19, 15, 15, 15, 15, 14, 15, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 445 240 [15, 14, 21, 14, 17, 17, 19, 16, 17, 14, 17, 14, 18, 15, 14, 15, 17, 15, 15, 17, 16, 16, 16, 17, 15, 15, 15, 16, 16, 16, 16, 15, 19, 15, 15, 16, 18, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 445 280 [15, 15, 16, 14, 16, 16, 16, 15, 15, 15, 15, 16, 17, 15, 15, 16, 14, 16, 18, 16, 14, 14, 15, 16, 15, 17, 15, 16, 15, 15, 15, 17, 14, 15, 14, 15, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 445 320 [17, 15, 17, 15, 15, 14, 17, 16, 15, 16, 17, 20, 15, 18, 17, 15, 14, 15, 17, 14, 15, 16, 17, 15, 16, 16, 15, 15, 16, 19, 15, 16, 15, 17, 15, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 445 360 [16, 16, 19, 17, 15, 16, 16, 15, 16, 15, 16, 14, 16, 15, 17, 15, 18, 15, 15, 21, 15, 16, 15, 17, 16, 14, 19, 16, 15, 17, 17, 16, 15, 14, 16, 14, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 445 400 [14, 16, 16, 18, 15, 14, 16, 16, 14, 15, 16, 15, 16, 15, 19, 16, 16, 21, 13, 17, 14, 17, 17, 14, 17, 15, 15, 16, 15, 16, 17, 15, 16, 20, 15, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 446
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 445 440 [14, 16, 17, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
