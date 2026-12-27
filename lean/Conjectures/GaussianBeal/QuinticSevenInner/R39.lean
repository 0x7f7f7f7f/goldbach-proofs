import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL39 : List Nat := [584, 585, 586, 587, 588, 589, 590, 591, 592, 593]

set_option maxHeartbeats 0 in
theorem rowsOK39 : ∀ t ∈ rowsL39, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 584
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 584 0 [14, 15, 14, 16, 15, 16, 17, 17, 17, 17, 18, 15, 17, 18, 17, 14, 17, 15, 15, 17, 16, 18, 14, 15, 17, 15, 15, 18, 16, 15, 16, 14, 17, 16, 17, 14, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 584 40 [16, 15, 16, 16, 17, 17, 16, 15, 15, 16, 17, 17, 15, 17, 14, 17, 16, 18, 17, 17, 17, 15, 17, 15, 17, 17, 16, 18, 16, 14, 16, 15, 15, 16, 14, 16, 17, 17, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 584 80 [16, 14, 15, 16, 15, 15, 15, 13, 15, 16, 15, 14, 15, 15, 16, 16, 14, 16, 17, 14, 16, 16, 16, 18, 16, 16, 18, 18, 16, 16, 17, 20, 18, 15, 16, 15, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 584 120 [18, 14, 14, 16, 17, 15, 17, 16, 18, 15, 15, 15, 16, 16, 15, 16, 17, 14, 16, 15, 16, 16, 15, 16, 14, 16, 17, 15, 15, 16, 17, 14, 17, 16, 17, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 584 160 [16, 15, 16, 15, 15, 14, 17, 19, 15, 16, 16, 16, 16, 19, 15, 17, 14, 16, 16, 21, 16, 15, 16, 16, 17, 15, 14, 16, 16, 17, 15, 14, 16, 16, 16, 17, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 584 200 [16, 14, 16, 17, 15, 15, 15, 16, 15, 16, 19, 16, 15, 14, 15, 14, 18, 17, 15, 15, 17, 14, 17, 16, 16, 18, 15, 15, 15, 14, 15, 15, 14, 15, 17, 15, 15, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 584 240 [16, 15, 16, 15, 17, 16, 17, 13, 17, 15, 16, 15, 15, 16, 16, 16, 16, 16, 16, 14, 17, 15, 16, 15, 14, 14, 16, 15, 16, 14, 13, 16, 15, 15, 16, 15, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 584 280 [15, 17, 16, 16, 17, 15, 16, 16, 16, 17, 14, 15, 15, 14, 15, 18, 15, 14, 15, 15, 16, 16, 13, 16, 16, 14, 17, 14, 15, 16, 15, 17, 16, 16, 16, 17, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 584 320 [17, 16, 17, 14, 16, 15, 16, 18, 15, 14, 17, 13, 16, 17, 16, 15, 15, 16, 16, 17, 14, 16, 15, 15, 16, 15, 15, 16, 16, 18, 16, 14, 16, 18, 20, 17, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 584 360 [16, 15, 18, 15, 16, 17, 15, 15, 14, 16, 18, 17, 17, 16, 16, 17, 18, 15, 15, 14, 15, 16, 16, 17, 15, 15, 18, 16, 15, 15, 14, 16, 18, 17, 16, 15, 15, 15, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 429
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 584 400 [14, 14, 16, 16, 18, 17, 17, 15, 16, 14, 17, 15, 15, 15, 15, 15, 17, 14, 15, 16, 15, 15, 14, 18, 15, 15, 20, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 429 * 429 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 585
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 585 0 [19, 16, 15, 16, 15, 17, 16, 15, 15, 18, 16, 15, 19, 18, 15, 16, 17, 15, 18, 15, 18, 17, 16, 17, 14, 18, 14, 14, 16, 16, 16, 15, 18, 17, 17, 16, 15, 13, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 585 40 [15, 15, 18, 16, 16, 16, 17, 16, 16, 15, 16, 16, 15, 16, 21, 17, 19, 14, 16, 17, 18, 16, 17, 18, 15, 15, 19, 17, 16, 17, 17, 15, 15, 15, 15, 15, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 585 80 [15, 13, 16, 17, 14, 13, 14, 16, 15, 17, 14, 14, 15, 15, 19, 15, 13, 16, 16, 15, 18, 17, 16, 15, 15, 16, 17, 15, 15, 14, 15, 15, 16, 16, 18, 16, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 585 120 [15, 18, 18, 18, 14, 18, 16, 15, 16, 14, 15, 15, 17, 14, 15, 15, 16, 15, 17, 15, 15, 16, 17, 17, 16, 15, 14, 14, 18, 16, 17, 16, 16, 15, 14, 18, 19, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 585 160 [15, 15, 17, 15, 16, 15, 16, 16, 15, 18, 14, 15, 14, 17, 15, 16, 17, 15, 14, 14, 15, 15, 15, 18, 16, 17, 15, 16, 18, 16, 16, 15, 17, 17, 17, 16, 17, 13, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 585 200 [19, 15, 19, 14, 16, 14, 19, 14, 15, 14, 17, 17, 16, 15, 15, 18, 16, 16, 16, 16, 13, 18, 16, 17, 15, 15, 15, 17, 16, 15, 15, 16, 16, 15, 16, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 585 240 [15, 18, 16, 16, 16, 17, 16, 18, 15, 17, 17, 19, 15, 16, 18, 14, 15, 14, 15, 14, 17, 15, 15, 14, 15, 16, 16, 14, 16, 16, 14, 15, 15, 16, 16, 18, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 585 280 [16, 15, 15, 16, 17, 18, 15, 15, 18, 16, 15, 15, 16, 19, 14, 16, 15, 17, 17, 18, 16, 18, 15, 18, 16, 17, 18, 17, 15, 15, 15, 16, 17, 16, 17, 14, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 585 320 [16, 16, 16, 14, 15, 16, 15, 20, 15, 20, 15, 14, 16, 16, 15, 15, 15, 15, 16, 15, 14, 18, 15, 17, 16, 16, 14, 17, 16, 16, 16, 15, 15, 15, 17, 14, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 585 360 [18, 16, 15, 17, 17, 18, 16, 17, 16, 17, 15, 17, 19, 16, 15, 16, 19, 14, 15, 15, 13, 15, 19, 14, 17, 16, 15, 19, 15, 14, 14, 15, 16, 15, 16, 16, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 427
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 585 400 [16, 16, 17, 15, 15, 15, 16, 14, 15, 15, 15, 19, 17, 17, 15, 16, 14, 15, 18, 16, 16, 16, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 427 * 427 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 586
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 586 0 [14, 14, 17, 16, 14, 19, 14, 18, 16, 17, 15, 15, 16, 16, 18, 14, 18, 19, 17, 15, 16, 14, 15, 15, 15, 15, 15, 15, 16, 16, 15, 14, 18, 19, 15, 16, 14, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 586 40 [15, 16, 16, 18, 16, 16, 17, 14, 15, 15, 16, 16, 15, 17, 15, 14, 16, 15, 19, 15, 15, 16, 19, 16, 17, 14, 16, 15, 19, 15, 15, 15, 17, 17, 15, 16, 15, 19, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 586 80 [16, 17, 17, 17, 18, 15, 14, 17, 14, 18, 15, 16, 15, 17, 18, 15, 16, 13, 16, 15, 15, 14, 16, 17, 15, 16, 15, 16, 14, 15, 15, 18, 18, 15, 17, 16, 18, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 586 120 [17, 16, 16, 15, 17, 17, 14, 17, 16, 15, 16, 17, 18, 16, 16, 16, 16, 15, 16, 15, 19, 15, 17, 15, 16, 16, 16, 15, 19, 14, 15, 15, 18, 15, 16, 16, 15, 19, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 586 160 [18, 16, 17, 16, 14, 17, 16, 15, 16, 16, 14, 14, 20, 17, 18, 15, 16, 15, 16, 16, 17, 19, 16, 15, 18, 16, 17, 15, 20, 16, 15, 14, 18, 16, 16, 17, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 586 200 [15, 14, 16, 17, 15, 15, 17, 14, 17, 15, 15, 15, 16, 16, 18, 16, 17, 16, 15, 14, 14, 16, 16, 16, 15, 15, 16, 18, 17, 16, 14, 16, 18, 17, 15, 17, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 586 240 [15, 14, 18, 15, 14, 16, 15, 17, 14, 18, 16, 17, 16, 15, 19, 16, 17, 15, 16, 18, 16, 16, 15, 15, 15, 14, 15, 18, 14, 14, 17, 16, 16, 15, 15, 16, 18, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 586 280 [15, 14, 16, 15, 17, 14, 15, 15, 16, 14, 15, 17, 13, 15, 16, 15, 17, 16, 15, 15, 17, 14, 15, 16, 16, 15, 16, 14, 16, 16, 17, 15, 14, 16, 14, 19, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 586 320 [16, 17, 15, 15, 17, 18, 14, 15, 15, 15, 14, 15, 15, 16, 15, 16, 14, 15, 16, 16, 16, 15, 17, 17, 15, 15, 18, 14, 18, 16, 16, 14, 15, 16, 15, 17, 15, 16, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 586 360 [15, 16, 14, 16, 16, 15, 14, 14, 16, 16, 15, 20, 15, 15, 15, 17, 19, 17, 16, 15, 17, 16, 14, 18, 16, 15, 16, 15, 14, 16, 15, 14, 16, 15, 17, 16, 17, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 426
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 586 400 [14, 15, 14, 15, 15, 15, 18, 18, 16, 16, 16, 14, 14, 16, 15, 16, 16, 15, 15, 15, 16, 15, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 426 * 426 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 587
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 587 0 [17, 16, 15, 13, 14, 16, 16, 15, 15, 16, 15, 16, 18, 16, 16, 14, 16, 15, 15, 15, 16, 16, 18, 15, 18, 14, 14, 18, 15, 16, 16, 15, 16, 15, 18, 14, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 587 40 [16, 17, 16, 16, 17, 17, 16, 15, 14, 15, 15, 17, 20, 16, 15, 15, 15, 16, 15, 14, 15, 16, 14, 15, 15, 16, 15, 16, 16, 17, 17, 15, 15, 17, 16, 15, 14, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 587 80 [16, 19, 17, 15, 18, 15, 15, 15, 15, 16, 15, 16, 16, 18, 16, 17, 15, 14, 16, 16, 16, 15, 15, 15, 15, 14, 16, 14, 17, 15, 16, 16, 18, 15, 15, 17, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 587 120 [16, 15, 17, 14, 15, 15, 15, 16, 16, 16, 14, 18, 17, 15, 18, 17, 15, 15, 16, 15, 14, 15, 17, 15, 17, 17, 15, 15, 14, 15, 15, 17, 15, 18, 15, 15, 17, 17, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 587 160 [16, 15, 18, 16, 17, 15, 16, 16, 15, 16, 18, 15, 15, 15, 16, 15, 16, 16, 16, 15, 17, 15, 16, 16, 15, 14, 15, 16, 15, 16, 16, 17, 15, 15, 16, 19, 16, 16, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 587 200 [17, 16, 15, 19, 16, 18, 15, 17, 14, 14, 16, 16, 15, 16, 15, 16, 14, 18, 15, 15, 17, 16, 17, 16, 15, 16, 15, 15, 16, 16, 16, 17, 16, 16, 16, 16, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 587 240 [16, 14, 13, 15, 18, 17, 17, 13, 16, 16, 17, 15, 14, 16, 16, 18, 17, 15, 17, 15, 16, 17, 16, 17, 15, 16, 17, 16, 15, 14, 14, 16, 15, 17, 16, 17, 15, 14, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 587 280 [15, 18, 18, 17, 16, 16, 17, 15, 15, 17, 15, 16, 16, 15, 15, 16, 15, 16, 15, 16, 17, 16, 15, 16, 15, 15, 14, 16, 15, 15, 15, 18, 18, 17, 17, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 587 320 [13, 17, 17, 15, 16, 17, 19, 18, 18, 16, 15, 15, 16, 14, 15, 15, 18, 16, 14, 16, 16, 14, 15, 17, 17, 18, 16, 15, 15, 15, 15, 15, 16, 15, 15, 15, 15, 19, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 587 360 [15, 16, 16, 18, 14, 15, 16, 16, 15, 14, 18, 15, 17, 15, 14, 16, 15, 16, 16, 15, 19, 15, 18, 17, 15, 17, 15, 15, 16, 16, 16, 15, 16, 19, 16, 17, 15, 16, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 424
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 587 400 [16, 16, 16, 19, 14, 16, 15, 15, 17, 15, 15, 15, 14, 17, 16, 15, 16, 14, 16, 17, 14, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 424 * 424 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 588
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 588 0 [14, 15, 14, 14, 16, 17, 15, 15, 16, 16, 15, 17, 16, 17, 16, 16, 16, 16, 14, 15, 15, 18, 15, 17, 14, 16, 16, 17, 16, 21, 17, 18, 15, 15, 19, 18, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 588 40 [16, 16, 17, 15, 16, 17, 15, 14, 16, 16, 17, 16, 13, 15, 16, 15, 15, 16, 14, 15, 17, 16, 17, 15, 15, 16, 14, 15, 16, 15, 16, 16, 15, 16, 16, 15, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 588 80 [15, 16, 16, 15, 17, 17, 20, 16, 18, 15, 15, 15, 16, 17, 18, 16, 16, 15, 14, 19, 16, 16, 16, 17, 15, 17, 16, 16, 16, 16, 15, 16, 14, 15, 15, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 588 120 [16, 16, 18, 18, 15, 14, 19, 15, 16, 15, 14, 15, 16, 16, 14, 15, 14, 15, 17, 17, 15, 14, 15, 16, 15, 16, 17, 16, 15, 15, 16, 16, 15, 15, 17, 15, 15, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 588 160 [17, 15, 15, 16, 15, 16, 16, 15, 15, 15, 17, 16, 18, 15, 16, 15, 16, 16, 16, 15, 15, 15, 19, 15, 18, 16, 14, 16, 15, 16, 15, 16, 16, 15, 16, 16, 17, 13, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 588 200 [15, 18, 16, 17, 14, 15, 17, 17, 16, 16, 16, 16, 15, 17, 18, 16, 15, 17, 15, 16, 17, 16, 17, 16, 16, 17, 16, 17, 18, 16, 15, 15, 17, 17, 14, 16, 15, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 588 240 [14, 15, 16, 16, 17, 16, 17, 17, 14, 15, 15, 14, 16, 15, 16, 16, 15, 17, 14, 16, 15, 16, 16, 15, 16, 16, 14, 17, 15, 19, 18, 16, 15, 15, 17, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 588 280 [15, 16, 17, 15, 15, 16, 15, 15, 16, 16, 19, 17, 15, 16, 16, 14, 16, 17, 15, 16, 16, 15, 14, 15, 14, 16, 17, 18, 16, 15, 14, 16, 16, 18, 17, 15, 17, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 588 320 [15, 15, 16, 15, 17, 16, 16, 15, 17, 15, 17, 15, 18, 15, 16, 18, 18, 18, 16, 18, 18, 15, 16, 16, 15, 16, 15, 17, 15, 16, 16, 15, 15, 17, 18, 17, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 588 360 [15, 17, 15, 19, 14, 16, 14, 16, 18, 15, 17, 19, 16, 16, 15, 15, 19, 16, 17, 17, 18, 16, 15, 16, 15, 16, 14, 15, 15, 19, 15, 16, 16, 18, 17, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 423
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 588 400 [17, 16, 16, 15, 18, 15, 21, 16, 15, 14, 16, 14, 16, 16, 17, 15, 18, 17, 15, 13, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 423 * 423 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 589
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 589 0 [17, 16, 16, 17, 16, 16, 15, 15, 15, 16, 18, 16, 18, 16, 16, 14, 16, 15, 16, 16, 14, 15, 16, 16, 17, 15, 16, 16, 16, 17, 15, 15, 13, 17, 15, 17, 20, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 589 40 [17, 18, 17, 15, 16, 18, 18, 16, 14, 15, 15, 15, 15, 16, 15, 18, 15, 18, 15, 19, 17, 17, 16, 17, 16, 16, 17, 14, 16, 20, 16, 16, 15, 15, 14, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 589 80 [15, 16, 15, 18, 16, 15, 17, 17, 15, 17, 15, 18, 15, 15, 17, 17, 21, 15, 15, 20, 14, 16, 16, 14, 16, 16, 18, 17, 15, 14, 17, 16, 15, 15, 15, 15, 15, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 589 120 [15, 15, 16, 15, 15, 17, 16, 16, 15, 16, 16, 17, 16, 18, 18, 16, 16, 16, 17, 15, 16, 17, 15, 15, 15, 18, 18, 16, 18, 15, 17, 18, 16, 15, 14, 16, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 589 160 [17, 15, 15, 14, 17, 17, 15, 16, 16, 15, 16, 15, 14, 19, 15, 15, 17, 17, 16, 15, 14, 15, 16, 17, 15, 17, 15, 14, 16, 16, 14, 17, 15, 16, 16, 17, 14, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 589 200 [16, 17, 16, 15, 14, 16, 15, 15, 15, 17, 16, 17, 15, 18, 16, 14, 15, 15, 15, 18, 16, 18, 16, 17, 15, 18, 15, 14, 16, 20, 15, 15, 17, 16, 16, 16, 15, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 589 240 [16, 13, 16, 15, 16, 17, 15, 17, 15, 15, 14, 15, 15, 15, 18, 16, 15, 15, 17, 18, 17, 16, 15, 16, 15, 16, 15, 17, 15, 15, 16, 16, 21, 15, 15, 16, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 589 280 [16, 18, 15, 15, 16, 16, 18, 15, 15, 16, 18, 15, 14, 20, 15, 16, 14, 18, 15, 16, 16, 16, 14, 15, 15, 15, 15, 18, 15, 15, 15, 14, 17, 15, 14, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 589 320 [15, 15, 16, 15, 16, 14, 19, 17, 15, 17, 18, 16, 16, 19, 16, 17, 17, 14, 16, 15, 15, 15, 16, 16, 18, 14, 14, 16, 15, 15, 16, 16, 14, 14, 18, 15, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 589 360 [15, 14, 16, 15, 15, 15, 18, 15, 15, 14, 16, 15, 13, 18, 16, 16, 17, 15, 15, 19, 17, 16, 17, 17, 16, 16, 16, 15, 15, 15, 15, 15, 15, 16, 17, 16, 16, 18, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 422
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 589 400 [16, 17, 16, 15, 16, 16, 17, 14, 17, 18, 16, 17, 15, 16, 16, 16, 18, 17, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 422 * 422 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 590
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 590 0 [16, 18, 17, 16, 15, 15, 16, 17, 14, 16, 15, 16, 16, 15, 17, 16, 16, 18, 15, 15, 15, 16, 15, 18, 14, 15, 14, 18, 16, 16, 15, 17, 15, 20, 15, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 590 40 [14, 16, 15, 14, 16, 15, 17, 18, 18, 15, 15, 16, 17, 18, 15, 19, 15, 16, 20, 18, 16, 15, 18, 16, 16, 15, 15, 16, 15, 16, 16, 17, 16, 14, 15, 16, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 590 80 [16, 16, 15, 14, 16, 15, 17, 14, 16, 16, 14, 20, 15, 16, 18, 15, 14, 15, 15, 17, 16, 15, 14, 16, 16, 14, 16, 16, 19, 15, 16, 16, 15, 15, 17, 15, 17, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 590 120 [19, 18, 16, 17, 20, 15, 16, 15, 16, 17, 14, 17, 15, 16, 16, 15, 15, 16, 16, 17, 15, 17, 15, 15, 15, 18, 15, 15, 15, 17, 16, 15, 16, 15, 18, 17, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 590 160 [16, 17, 16, 15, 18, 15, 15, 15, 18, 17, 15, 20, 16, 17, 15, 14, 15, 18, 15, 17, 18, 15, 18, 15, 16, 16, 15, 16, 17, 18, 15, 15, 16, 15, 18, 16, 14, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 590 200 [15, 16, 16, 14, 16, 15, 17, 16, 16, 15, 17, 16, 15, 15, 15, 16, 20, 15, 17, 15, 18, 16, 16, 16, 16, 16, 15, 14, 15, 16, 14, 15, 15, 16, 18, 16, 14, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 590 240 [16, 15, 15, 17, 17, 18, 17, 15, 15, 14, 16, 15, 14, 17, 15, 16, 15, 17, 15, 15, 16, 16, 15, 17, 16, 16, 16, 15, 14, 14, 18, 16, 16, 16, 14, 16, 17, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 590 280 [14, 17, 16, 15, 15, 15, 16, 16, 13, 17, 16, 16, 14, 15, 15, 19, 16, 15, 18, 16, 16, 15, 15, 15, 17, 17, 17, 16, 15, 17, 15, 17, 15, 22, 19, 14, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 590 320 [17, 15, 14, 14, 16, 14, 14, 16, 15, 15, 14, 16, 17, 15, 15, 14, 16, 16, 18, 15, 16, 16, 16, 17, 15, 14, 13, 15, 17, 13, 16, 17, 16, 16, 16, 18, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 590 360 [16, 16, 16, 17, 16, 18, 14, 17, 15, 16, 18, 17, 15, 17, 15, 16, 16, 16, 17, 14, 15, 19, 16, 14, 15, 16, 15, 16, 15, 14, 16, 17, 15, 14, 16, 16, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 420
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 590 400 [14, 16, 15, 16, 16, 19, 14, 17, 15, 15, 15, 16, 17, 15, 16, 17, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 420 * 420 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 591
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 591 0 [17, 16, 17, 16, 15, 17, 15, 18, 16, 19, 14, 18, 18, 16, 17, 15, 15, 16, 16, 15, 19, 16, 16, 15, 16, 18, 17, 14, 15, 15, 14, 16, 15, 16, 16, 17, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 591 40 [14, 15, 16, 18, 17, 14, 16, 17, 17, 15, 16, 16, 14, 15, 18, 15, 18, 15, 18, 16, 15, 16, 15, 17, 15, 17, 18, 15, 16, 16, 15, 15, 19, 16, 16, 15, 18, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 591 80 [14, 18, 16, 15, 16, 15, 14, 16, 15, 16, 17, 16, 17, 15, 16, 16, 16, 14, 15, 17, 17, 18, 16, 13, 15, 17, 15, 16, 17, 17, 15, 18, 15, 14, 18, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 591 120 [15, 14, 15, 16, 16, 17, 16, 15, 16, 14, 16, 14, 15, 15, 17, 15, 15, 16, 14, 19, 14, 13, 17, 15, 16, 15, 16, 15, 17, 15, 15, 16, 14, 16, 15, 18, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 591 160 [17, 16, 15, 15, 15, 14, 16, 14, 15, 18, 17, 16, 15, 14, 16, 17, 17, 16, 16, 15, 15, 15, 16, 16, 16, 16, 18, 17, 18, 16, 15, 15, 16, 18, 17, 16, 15, 18, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 591 200 [18, 16, 14, 15, 17, 18, 15, 14, 16, 18, 15, 15, 15, 15, 16, 15, 14, 15, 16, 16, 16, 17, 15, 14, 19, 14, 15, 17, 15, 16, 18, 15, 15, 16, 14, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 591 240 [17, 16, 14, 15, 16, 17, 18, 17, 22, 18, 16, 17, 16, 15, 14, 17, 15, 16, 15, 14, 14, 17, 14, 14, 15, 15, 15, 15, 15, 15, 16, 14, 14, 18, 20, 16, 14, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 591 280 [18, 18, 15, 14, 16, 14, 18, 15, 17, 15, 15, 15, 15, 17, 16, 17, 16, 18, 16, 18, 15, 16, 16, 15, 16, 15, 14, 17, 17, 17, 18, 15, 15, 15, 16, 16, 15, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 591 320 [14, 14, 15, 14, 15, 17, 16, 15, 14, 17, 17, 16, 15, 14, 16, 14, 17, 16, 19, 15, 19, 15, 17, 15, 15, 17, 15, 14, 15, 17, 16, 15, 15, 17, 16, 17, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 591 360 [16, 18, 16, 15, 15, 21, 16, 20, 15, 16, 17, 17, 15, 16, 16, 14, 18, 16, 15, 17, 17, 15, 16, 17, 14, 14, 16, 18, 16, 16, 14, 15, 16, 16, 17, 15, 15, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 419
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 591 400 [16, 16, 16, 15, 17, 15, 15, 17, 15, 17, 16, 14, 16, 16, 16, 18, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 419 * 419 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 592
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 592 0 [16, 15, 16, 18, 14, 15, 17, 16, 16, 15, 15, 15, 16, 16, 15, 16, 17, 15, 15, 14, 14, 16, 16, 16, 16, 16, 17, 20, 17, 16, 16, 16, 17, 16, 15, 14, 17, 19, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 592 40 [16, 18, 16, 15, 15, 15, 15, 17, 15, 15, 20, 16, 16, 16, 15, 16, 15, 15, 19, 16, 15, 17, 14, 17, 14, 17, 16, 19, 15, 14, 14, 15, 16, 18, 14, 16, 20, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 592 80 [15, 14, 15, 15, 15, 16, 15, 17, 18, 17, 14, 16, 16, 15, 17, 14, 15, 15, 16, 16, 15, 16, 16, 17, 18, 15, 14, 15, 16, 16, 17, 13, 15, 14, 17, 15, 19, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 592 120 [19, 15, 17, 15, 16, 16, 15, 17, 15, 15, 16, 17, 15, 16, 17, 21, 20, 16, 17, 18, 17, 15, 15, 15, 14, 14, 18, 16, 16, 14, 21, 16, 18, 16, 16, 17, 15, 15, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 592 160 [15, 14, 19, 16, 16, 15, 18, 14, 17, 15, 16, 14, 16, 15, 18, 15, 16, 15, 17, 15, 18, 19, 15, 16, 18, 16, 15, 14, 16, 16, 15, 16, 17, 15, 15, 16, 16, 19, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 592 200 [16, 15, 17, 18, 16, 15, 14, 16, 18, 16, 15, 16, 16, 16, 18, 16, 19, 15, 15, 19, 17, 20, 14, 19, 15, 15, 15, 16, 15, 18, 16, 15, 17, 14, 16, 16, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 592 240 [14, 15, 19, 15, 17, 16, 16, 16, 16, 15, 16, 16, 15, 16, 15, 17, 16, 16, 16, 17, 16, 15, 17, 14, 15, 15, 14, 16, 15, 16, 13, 17, 16, 17, 16, 14, 14, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 592 280 [16, 16, 16, 16, 17, 15, 16, 15, 15, 15, 17, 18, 15, 14, 16, 16, 14, 17, 14, 16, 15, 15, 16, 15, 17, 16, 20, 17, 15, 13, 15, 15, 15, 14, 16, 16, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 592 320 [17, 16, 16, 16, 16, 14, 15, 14, 18, 16, 16, 16, 16, 16, 16, 16, 14, 15, 16, 14, 16, 15, 16, 17, 13, 16, 14, 15, 15, 16, 18, 15, 15, 18, 15, 16, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 592 360 [18, 17, 15, 15, 16, 15, 15, 15, 14, 16, 15, 16, 17, 16, 16, 15, 15, 15, 17, 16, 15, 18, 15, 15, 15, 15, 15, 21, 17, 18, 17, 15, 15, 16, 17, 14, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 417
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 592 400 [14, 14, 15, 16, 15, 14, 17, 16, 15, 15, 15, 15, 16, 16, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 417 * 417 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 593
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 593 0 [16, 16, 15, 17, 16, 21, 16, 15, 15, 19, 14, 16, 15, 18, 15, 14, 17, 16, 16, 17, 16, 16, 16, 15, 17, 15, 16, 18, 17, 16, 17, 16, 16, 16, 17, 16, 17, 19, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 593 40 [16, 14, 16, 15, 15, 16, 19, 15, 15, 15, 17, 15, 16, 16, 17, 14, 15, 17, 16, 15, 16, 15, 17, 15, 16, 15, 15, 15, 16, 17, 14, 14, 16, 14, 17, 16, 16, 15, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 593 80 [17, 14, 17, 15, 16, 16, 17, 17, 16, 16, 16, 14, 16, 17, 18, 17, 16, 18, 17, 15, 16, 18, 14, 16, 15, 16, 15, 14, 15, 16, 15, 16, 15, 15, 17, 15, 17, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 593 120 [18, 16, 15, 15, 14, 20, 16, 16, 15, 18, 14, 15, 17, 15, 16, 16, 16, 15, 15, 17, 15, 15, 17, 16, 15, 15, 15, 18, 15, 17, 15, 17, 16, 14, 15, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 593 160 [15, 14, 17, 14, 18, 16, 17, 15, 16, 15, 15, 14, 15, 15, 15, 19, 19, 15, 18, 15, 14, 18, 15, 14, 15, 20, 15, 15, 15, 16, 15, 21, 15, 16, 18, 14, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 593 200 [17, 15, 17, 14, 15, 15, 17, 17, 18, 16, 18, 16, 17, 18, 15, 16, 16, 19, 18, 17, 15, 16, 16, 15, 14, 17, 15, 17, 14, 14, 16, 15, 14, 15, 15, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 593 240 [16, 14, 16, 15, 14, 17, 15, 15, 15, 16, 15, 16, 16, 15, 15, 21, 17, 15, 17, 16, 15, 16, 18, 15, 15, 16, 17, 14, 14, 16, 15, 16, 16, 19, 17, 14, 21, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 593 280 [20, 16, 15, 15, 17, 15, 16, 16, 16, 15, 16, 16, 17, 15, 14, 16, 16, 16, 16, 15, 15, 18, 13, 19, 16, 15, 15, 16, 16, 15, 15, 17, 16, 14, 16, 15, 18, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 593 320 [16, 17, 18, 17, 16, 16, 17, 15, 16, 15, 18, 15, 17, 15, 16, 15, 14, 16, 17, 16, 17, 18, 17, 16, 16, 15, 15, 16, 16, 16, 15, 15, 15, 17, 15, 17, 17, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 593 360 [14, 15, 18, 15, 14, 15, 17, 17, 13, 14, 14, 15, 16, 17, 14, 15, 15, 15, 14, 16, 16, 16, 14, 16, 16, 15, 16, 15, 16, 16, 17, 17, 17, 17, 17, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 416
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 593 400 [17, 15, 16, 15, 15, 16, 14, 16, 16, 15, 20, 15, 14, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 416 * 416 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
