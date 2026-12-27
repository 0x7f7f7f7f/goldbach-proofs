import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL37 : List Nat := [564, 565, 566, 567, 568, 569, 570, 571, 572, 573]

set_option maxHeartbeats 0 in
theorem rowsOK37 : ∀ t ∈ rowsL37, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 564
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 564 0 [17, 15, 15, 17, 16, 16, 15, 15, 16, 18, 16, 15, 15, 15, 15, 16, 15, 15, 17, 16, 15, 17, 16, 15, 15, 16, 19, 15, 17, 16, 16, 15, 18, 15, 15, 16, 19, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 564 40 [14, 16, 16, 15, 16, 15, 16, 16, 17, 16, 16, 17, 15, 16, 17, 15, 18, 16, 16, 16, 18, 17, 14, 15, 18, 17, 16, 14, 16, 15, 16, 15, 14, 15, 17, 16, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 564 80 [14, 15, 15, 15, 15, 20, 15, 17, 16, 18, 15, 15, 17, 18, 16, 15, 16, 15, 13, 18, 15, 18, 16, 15, 16, 15, 15, 15, 15, 15, 15, 16, 16, 16, 15, 17, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 564 120 [15, 17, 17, 16, 15, 17, 15, 17, 15, 17, 14, 18, 16, 16, 17, 18, 15, 16, 17, 15, 16, 15, 17, 17, 15, 16, 16, 16, 14, 17, 15, 15, 17, 16, 15, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 564 160 [17, 15, 17, 14, 14, 16, 16, 14, 15, 23, 18, 14, 16, 16, 16, 16, 19, 17, 16, 15, 16, 16, 15, 17, 15, 16, 16, 19, 16, 16, 14, 15, 15, 15, 15, 17, 15, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 564 200 [15, 15, 14, 15, 16, 15, 15, 15, 16, 16, 15, 17, 18, 16, 17, 14, 15, 17, 17, 16, 15, 14, 16, 17, 16, 15, 16, 15, 16, 18, 15, 18, 16, 14, 17, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 564 240 [16, 15, 14, 16, 16, 16, 14, 15, 15, 15, 17, 16, 15, 16, 16, 15, 19, 15, 16, 17, 15, 15, 16, 14, 16, 17, 16, 14, 14, 15, 15, 15, 16, 15, 17, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 564 280 [16, 14, 15, 18, 17, 19, 14, 17, 16, 15, 17, 16, 15, 15, 16, 16, 15, 15, 17, 15, 18, 18, 16, 16, 16, 17, 14, 15, 16, 16, 16, 14, 17, 15, 15, 16, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 564 320 [16, 16, 15, 17, 15, 14, 15, 15, 15, 15, 15, 16, 16, 17, 15, 18, 15, 15, 16, 15, 17, 17, 16, 15, 17, 15, 18, 15, 17, 15, 18, 16, 16, 16, 15, 16, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 564 360 [15, 17, 14, 17, 14, 15, 16, 16, 15, 16, 15, 16, 15, 16, 18, 16, 15, 16, 16, 17, 15, 16, 16, 14, 17, 14, 16, 15, 15, 15, 15, 15, 15, 15, 15, 17, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 564 400 [15, 16, 15, 15, 16, 15, 16, 15, 16, 16, 16, 19, 16, 17, 17, 16, 15, 16, 16, 17, 15, 15, 17, 16, 18, 14, 14, 16, 16, 15, 16, 16, 16, 14, 16, 15, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 455
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 564 440 [17, 15, 16, 15, 17, 15, 17, 16, 18, 16, 17, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 455 * 455 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 565
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 565 0 [19, 16, 18, 17, 16, 17, 17, 16, 16, 14, 14, 16, 16, 15, 16, 15, 16, 16, 16, 19, 16, 16, 18, 16, 17, 17, 16, 16, 16, 16, 17, 14, 17, 16, 19, 15, 16, 17, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 565 40 [21, 17, 14, 15, 15, 18, 15, 15, 15, 15, 15, 16, 18, 15, 16, 16, 15, 16, 14, 15, 16, 14, 15, 15, 16, 15, 19, 15, 15, 15, 14, 16, 19, 15, 15, 14, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 565 80 [14, 15, 18, 16, 17, 16, 18, 15, 15, 15, 14, 16, 15, 15, 16, 14, 17, 18, 16, 16, 19, 18, 16, 14, 14, 15, 19, 17, 16, 15, 14, 14, 17, 15, 16, 18, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 565 120 [14, 17, 15, 15, 18, 15, 16, 15, 17, 16, 15, 15, 20, 18, 14, 15, 15, 17, 17, 14, 17, 15, 17, 15, 16, 18, 15, 15, 15, 15, 16, 16, 16, 17, 16, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 565 160 [19, 21, 16, 16, 14, 15, 18, 18, 15, 14, 15, 16, 17, 18, 15, 15, 17, 16, 16, 16, 15, 16, 15, 14, 16, 16, 19, 16, 16, 15, 16, 16, 17, 16, 15, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 565 200 [18, 18, 18, 15, 19, 18, 14, 16, 18, 16, 15, 17, 16, 15, 15, 15, 16, 15, 14, 18, 15, 15, 18, 16, 15, 17, 14, 15, 16, 15, 15, 15, 14, 16, 15, 16, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 565 240 [16, 15, 17, 13, 16, 15, 18, 15, 16, 15, 16, 17, 16, 16, 16, 17, 15, 19, 15, 17, 15, 17, 18, 15, 14, 17, 16, 15, 16, 15, 15, 17, 16, 16, 15, 15, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 565 280 [16, 15, 20, 15, 16, 17, 17, 16, 14, 20, 16, 18, 15, 15, 16, 17, 15, 16, 15, 14, 14, 17, 15, 16, 15, 14, 14, 15, 16, 16, 17, 15, 16, 16, 16, 15, 14, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 565 320 [15, 18, 17, 17, 14, 16, 18, 16, 15, 17, 17, 16, 14, 14, 18, 16, 17, 16, 16, 14, 15, 19, 17, 16, 15, 17, 16, 16, 17, 14, 16, 15, 17, 16, 16, 16, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 565 360 [14, 15, 15, 15, 16, 15, 16, 16, 15, 15, 16, 14, 15, 17, 14, 18, 15, 16, 18, 16, 17, 14, 17, 17, 16, 16, 15, 15, 16, 15, 15, 17, 15, 14, 15, 14, 15, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 565 400 [15, 15, 16, 20, 16, 16, 16, 18, 17, 16, 15, 16, 14, 15, 16, 15, 15, 16, 13, 17, 17, 15, 17, 15, 15, 19, 15, 15, 15, 16, 15, 16, 14, 16, 16, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 453
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 565 440 [13, 15, 14, 17, 15, 15, 15, 15, 15, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 453 * 453 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 566
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 566 0 [15, 16, 14, 14, 16, 15, 15, 16, 15, 17, 15, 16, 14, 16, 15, 15, 15, 17, 15, 16, 15, 17, 17, 14, 18, 16, 18, 16, 16, 15, 16, 15, 19, 16, 16, 16, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 566 40 [16, 14, 15, 16, 17, 15, 15, 15, 16, 15, 15, 16, 17, 15, 15, 17, 17, 15, 14, 15, 15, 14, 18, 14, 15, 14, 16, 15, 17, 15, 15, 18, 15, 14, 16, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 566 80 [19, 16, 17, 18, 18, 17, 16, 16, 19, 15, 18, 14, 16, 17, 15, 15, 16, 16, 15, 16, 15, 17, 16, 16, 15, 15, 14, 14, 16, 15, 14, 16, 15, 15, 20, 18, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 566 120 [15, 16, 13, 15, 15, 16, 16, 16, 15, 15, 15, 15, 15, 15, 14, 15, 15, 15, 14, 17, 15, 17, 16, 16, 16, 14, 16, 17, 16, 16, 17, 17, 16, 16, 17, 14, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 566 160 [16, 16, 15, 15, 16, 16, 18, 15, 14, 15, 16, 15, 19, 17, 15, 18, 15, 16, 16, 15, 16, 17, 16, 15, 16, 15, 16, 16, 17, 18, 17, 15, 15, 15, 15, 16, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 566 200 [15, 17, 16, 13, 19, 15, 16, 15, 18, 15, 16, 15, 18, 15, 15, 17, 15, 17, 15, 16, 16, 14, 17, 17, 15, 15, 15, 18, 14, 16, 17, 15, 16, 15, 16, 15, 15, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 566 240 [15, 14, 16, 16, 14, 15, 15, 14, 15, 19, 14, 16, 15, 16, 15, 15, 16, 16, 14, 15, 14, 20, 17, 15, 14, 16, 15, 16, 15, 15, 16, 17, 15, 17, 16, 14, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 566 280 [16, 16, 14, 16, 16, 16, 16, 16, 19, 17, 15, 17, 18, 15, 15, 14, 15, 16, 16, 16, 15, 17, 14, 18, 16, 15, 15, 17, 14, 16, 17, 14, 14, 15, 16, 16, 17, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 566 320 [17, 16, 17, 16, 16, 15, 15, 17, 15, 16, 16, 18, 16, 16, 15, 17, 20, 15, 16, 17, 15, 19, 17, 14, 17, 16, 13, 16, 15, 18, 15, 15, 17, 17, 16, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 566 360 [16, 16, 15, 15, 15, 15, 15, 17, 16, 14, 17, 16, 15, 17, 15, 15, 15, 14, 17, 17, 15, 16, 15, 16, 15, 16, 14, 14, 16, 15, 16, 15, 15, 17, 16, 15, 14, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 566 400 [16, 15, 17, 14, 18, 15, 15, 16, 16, 18, 18, 16, 15, 15, 16, 15, 15, 15, 17, 16, 18, 14, 14, 15, 14, 16, 15, 16, 19, 16, 14, 14, 18, 15, 15, 16, 19, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 452
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 566 440 [15, 16, 13, 16, 17, 16, 16, 14, 14, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 452 * 452 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 567
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 567 0 [19, 15, 16, 17, 16, 15, 18, 16, 15, 16, 16, 14, 16, 16, 17, 16, 16, 16, 15, 14, 16, 15, 16, 20, 18, 16, 14, 15, 16, 17, 14, 19, 17, 17, 15, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 567 40 [17, 15, 19, 16, 17, 16, 16, 16, 15, 15, 14, 14, 15, 15, 15, 16, 14, 17, 15, 17, 14, 16, 15, 17, 15, 15, 15, 18, 15, 15, 15, 18, 15, 17, 17, 16, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 567 80 [15, 16, 18, 15, 17, 17, 17, 17, 15, 19, 16, 15, 16, 14, 17, 15, 16, 15, 16, 15, 14, 16, 15, 14, 18, 15, 16, 16, 16, 17, 16, 15, 17, 15, 16, 16, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 567 120 [16, 20, 16, 19, 15, 16, 14, 15, 17, 15, 16, 15, 17, 15, 16, 15, 15, 17, 17, 16, 16, 15, 17, 16, 14, 18, 15, 15, 15, 16, 16, 15, 16, 16, 16, 18, 16, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 567 160 [15, 15, 16, 17, 15, 16, 15, 16, 16, 16, 16, 15, 14, 16, 18, 16, 15, 16, 16, 15, 16, 15, 15, 16, 18, 17, 17, 17, 17, 17, 16, 17, 15, 15, 15, 15, 15, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 567 200 [18, 16, 16, 16, 19, 16, 18, 15, 16, 15, 14, 16, 16, 14, 14, 16, 17, 13, 16, 16, 17, 17, 15, 15, 15, 16, 18, 15, 16, 16, 15, 15, 17, 15, 16, 14, 14, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 567 240 [16, 15, 20, 17, 18, 16, 16, 16, 15, 14, 16, 16, 16, 16, 15, 14, 18, 18, 15, 17, 18, 14, 18, 18, 17, 15, 15, 15, 15, 17, 15, 13, 15, 15, 16, 15, 14, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 567 280 [15, 16, 17, 16, 17, 14, 15, 18, 16, 16, 15, 15, 15, 15, 15, 16, 15, 17, 16, 16, 15, 19, 15, 15, 16, 16, 14, 16, 16, 15, 15, 16, 16, 15, 16, 19, 16, 15, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 567 320 [17, 17, 15, 15, 14, 18, 16, 16, 14, 15, 16, 14, 17, 16, 14, 15, 17, 16, 17, 14, 16, 15, 18, 15, 16, 15, 16, 17, 16, 16, 15, 15, 15, 16, 15, 16, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 567 360 [16, 16, 16, 18, 18, 15, 16, 14, 15, 19, 15, 16, 19, 15, 15, 17, 18, 16, 15, 17, 15, 17, 15, 17, 16, 14, 14, 16, 17, 15, 15, 15, 15, 16, 18, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 567 400 [14, 17, 16, 17, 15, 16, 17, 14, 20, 19, 16, 15, 17, 15, 16, 14, 16, 15, 15, 16, 18, 17, 15, 14, 15, 17, 14, 16, 15, 15, 16, 15, 15, 15, 14, 16, 14, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 451
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 567 440 [15, 15, 17, 16, 17, 16, 17, 14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 451 * 451 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 568
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 568 0 [17, 16, 16, 18, 16, 17, 16, 16, 17, 15, 15, 16, 15, 17, 16, 18, 17, 17, 15, 13, 18, 20, 14, 16, 17, 14, 17, 17, 14, 14, 15, 16, 17, 14, 14, 15, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 568 40 [15, 15, 15, 14, 17, 19, 16, 15, 18, 16, 15, 17, 14, 15, 16, 15, 16, 15, 17, 17, 15, 14, 17, 18, 18, 15, 18, 15, 15, 17, 15, 15, 19, 21, 15, 16, 15, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 568 80 [14, 16, 16, 19, 17, 17, 15, 16, 15, 16, 15, 14, 15, 16, 15, 17, 15, 16, 16, 16, 14, 17, 16, 17, 16, 18, 15, 15, 16, 17, 16, 17, 17, 15, 17, 17, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 568 120 [16, 17, 15, 16, 16, 16, 18, 17, 17, 16, 16, 14, 16, 16, 17, 17, 17, 16, 16, 17, 15, 17, 14, 17, 15, 16, 16, 14, 17, 16, 16, 15, 16, 14, 15, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 568 160 [16, 21, 14, 15, 14, 15, 17, 15, 15, 18, 15, 16, 16, 15, 17, 18, 16, 16, 18, 15, 15, 15, 15, 15, 18, 15, 16, 16, 17, 15, 16, 15, 16, 15, 15, 16, 16, 18, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 568 200 [18, 15, 14, 16, 15, 15, 16, 16, 15, 15, 16, 14, 15, 16, 18, 16, 14, 16, 18, 17, 18, 18, 16, 15, 17, 16, 15, 15, 16, 19, 18, 17, 16, 16, 15, 18, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 568 240 [17, 17, 16, 16, 16, 15, 14, 17, 15, 15, 17, 16, 16, 15, 16, 15, 16, 15, 16, 14, 15, 16, 17, 16, 16, 14, 14, 15, 15, 15, 16, 15, 15, 15, 16, 16, 16, 14, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 568 280 [15, 14, 17, 15, 17, 16, 14, 16, 15, 16, 14, 14, 17, 17, 16, 16, 15, 15, 15, 16, 16, 16, 15, 16, 15, 15, 15, 15, 16, 16, 17, 15, 14, 15, 15, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 568 320 [16, 15, 15, 15, 18, 16, 17, 16, 18, 17, 15, 17, 16, 15, 15, 16, 16, 16, 17, 16, 18, 16, 15, 15, 17, 15, 15, 13, 14, 15, 15, 16, 16, 16, 17, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 568 360 [16, 17, 16, 17, 15, 18, 14, 15, 18, 17, 17, 17, 14, 15, 18, 15, 16, 16, 16, 17, 17, 16, 18, 17, 15, 15, 17, 15, 16, 17, 19, 15, 15, 15, 14, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 568 400 [16, 19, 16, 15, 15, 16, 17, 16, 15, 14, 17, 15, 16, 15, 15, 16, 22, 20, 15, 16, 15, 17, 16, 18, 18, 16, 15, 15, 17, 15, 17, 17, 17, 16, 16, 15, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 450
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 568 440 [16, 16, 15, 16, 18, 14, 13, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 450 * 450 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 569
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 569 0 [15, 20, 15, 16, 15, 15, 17, 15, 16, 18, 15, 15, 14, 14, 17, 15, 15, 14, 14, 16, 17, 15, 16, 16, 17, 15, 16, 16, 15, 15, 18, 14, 16, 17, 16, 16, 15, 19, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 569 40 [16, 14, 14, 15, 14, 18, 15, 17, 15, 16, 17, 15, 16, 15, 15, 16, 15, 15, 16, 15, 18, 15, 18, 15, 19, 15, 16, 16, 17, 16, 16, 15, 17, 15, 14, 17, 15, 17, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 569 80 [15, 19, 16, 16, 18, 16, 15, 17, 16, 15, 15, 16, 14, 16, 16, 15, 15, 14, 15, 16, 17, 15, 15, 15, 16, 15, 16, 15, 15, 15, 15, 15, 14, 15, 15, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 569 120 [15, 17, 14, 17, 15, 16, 16, 17, 16, 16, 16, 16, 15, 16, 17, 15, 18, 18, 18, 18, 15, 18, 16, 14, 17, 17, 17, 17, 16, 16, 15, 17, 14, 14, 16, 15, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 569 160 [15, 17, 14, 13, 14, 15, 14, 17, 15, 15, 17, 15, 18, 17, 17, 15, 16, 16, 15, 17, 16, 17, 19, 17, 15, 15, 15, 17, 18, 18, 17, 16, 19, 15, 15, 16, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 569 200 [13, 15, 16, 16, 16, 17, 17, 16, 17, 16, 15, 16, 14, 14, 16, 19, 15, 14, 15, 18, 17, 15, 15, 16, 14, 16, 15, 14, 15, 18, 16, 14, 16, 16, 16, 18, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 569 240 [17, 17, 16, 15, 15, 16, 17, 16, 16, 18, 17, 16, 17, 17, 18, 18, 15, 15, 16, 17, 14, 14, 14, 15, 14, 15, 17, 15, 16, 17, 18, 17, 15, 17, 15, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 569 280 [14, 17, 18, 16, 15, 15, 17, 14, 14, 16, 17, 18, 14, 16, 15, 14, 16, 14, 16, 17, 14, 17, 16, 14, 18, 14, 16, 14, 16, 15, 15, 16, 16, 15, 17, 17, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 569 320 [16, 15, 15, 17, 16, 18, 15, 17, 14, 18, 15, 15, 15, 14, 15, 14, 15, 15, 17, 15, 16, 14, 16, 16, 15, 16, 17, 20, 20, 15, 15, 17, 18, 15, 15, 16, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 569 360 [15, 15, 16, 15, 15, 16, 14, 18, 16, 17, 15, 14, 16, 17, 16, 18, 15, 16, 17, 15, 17, 16, 15, 14, 15, 17, 16, 18, 15, 16, 16, 15, 16, 17, 18, 16, 14, 18, 20, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 569 400 [18, 15, 15, 15, 18, 15, 15, 15, 16, 14, 14, 16, 16, 17, 15, 16, 16, 16, 16, 16, 16, 17, 15, 18, 15, 15, 15, 16, 17, 14, 14, 15, 17, 17, 18, 16, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 448
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 569 440 [16, 16, 16, 16, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 448 * 448 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 570
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 570 0 [21, 15, 15, 15, 15, 16, 15, 15, 16, 15, 16, 15, 16, 14, 16, 18, 18, 16, 15, 16, 20, 15, 16, 16, 16, 15, 16, 16, 17, 15, 16, 15, 13, 16, 15, 14, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 570 40 [16, 14, 14, 18, 16, 17, 16, 16, 15, 15, 16, 15, 16, 16, 17, 14, 17, 15, 17, 15, 15, 16, 18, 15, 15, 15, 15, 13, 15, 17, 14, 17, 15, 16, 15, 16, 15, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 570 80 [18, 16, 13, 17, 17, 15, 16, 15, 16, 15, 14, 17, 17, 18, 15, 20, 17, 15, 18, 18, 17, 14, 17, 15, 16, 16, 17, 19, 15, 15, 17, 15, 18, 16, 17, 17, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 570 120 [16, 15, 16, 18, 15, 15, 16, 18, 15, 16, 15, 15, 16, 15, 16, 19, 18, 16, 17, 16, 17, 14, 14, 15, 16, 17, 17, 15, 16, 16, 17, 15, 15, 15, 16, 16, 18, 15, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 570 160 [17, 20, 17, 15, 15, 16, 17, 16, 17, 15, 16, 16, 15, 19, 14, 15, 15, 15, 15, 19, 15, 15, 16, 19, 15, 15, 14, 16, 15, 17, 14, 17, 17, 16, 15, 16, 19, 14, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 570 200 [15, 14, 16, 15, 15, 16, 17, 15, 15, 16, 16, 17, 13, 15, 16, 14, 15, 17, 15, 15, 15, 16, 15, 16, 18, 14, 16, 19, 15, 16, 15, 15, 17, 15, 16, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 570 240 [15, 14, 16, 16, 16, 16, 17, 14, 15, 17, 14, 14, 16, 15, 17, 15, 18, 15, 15, 15, 17, 14, 17, 15, 17, 17, 15, 16, 17, 16, 16, 18, 15, 13, 17, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 570 280 [17, 16, 20, 16, 14, 16, 15, 15, 16, 16, 16, 14, 16, 15, 15, 14, 16, 16, 14, 14, 17, 17, 15, 16, 16, 16, 17, 15, 17, 18, 16, 14, 14, 15, 16, 16, 15, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 570 320 [17, 15, 15, 16, 15, 15, 17, 16, 17, 15, 17, 15, 15, 16, 15, 16, 16, 16, 16, 18, 17, 19, 17, 15, 17, 16, 14, 15, 15, 14, 18, 16, 15, 18, 15, 16, 17, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 570 360 [16, 16, 16, 15, 19, 16, 16, 17, 16, 14, 16, 16, 14, 15, 16, 14, 18, 17, 17, 15, 15, 15, 16, 16, 15, 15, 16, 16, 14, 16, 17, 18, 17, 17, 16, 14, 15, 19, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 570 400 [18, 15, 16, 14, 15, 15, 15, 15, 15, 15, 16, 16, 17, 13, 17, 17, 17, 15, 17, 15, 15, 15, 16, 17, 14, 15, 16, 19, 15, 16, 14, 16, 18, 14, 15, 15, 19, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 447
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 570 440 [16, 16, 16, 18, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 447 * 447 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 571
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 571 0 [17, 16, 16, 15, 15, 16, 15, 17, 15, 14, 16, 16, 14, 18, 13, 15, 16, 16, 16, 16, 17, 16, 15, 16, 15, 16, 17, 16, 15, 14, 16, 17, 15, 15, 17, 16, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 571 40 [17, 17, 14, 14, 16, 16, 15, 16, 16, 16, 18, 14, 14, 17, 16, 15, 16, 14, 15, 15, 17, 18, 19, 16, 15, 16, 15, 14, 17, 15, 15, 16, 20, 16, 15, 17, 16, 18, 15, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 571 80 [17, 17, 17, 19, 18, 16, 16, 16, 16, 16, 17, 15, 16, 17, 15, 20, 14, 15, 14, 17, 14, 16, 16, 16, 14, 17, 17, 15, 15, 21, 15, 17, 14, 15, 14, 16, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 571 120 [16, 17, 16, 16, 18, 19, 17, 18, 14, 16, 14, 16, 14, 17, 15, 16, 15, 16, 15, 14, 15, 18, 16, 15, 17, 17, 14, 16, 16, 17, 16, 14, 16, 16, 21, 15, 18, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 571 160 [16, 14, 15, 16, 15, 14, 17, 16, 15, 17, 16, 16, 17, 15, 15, 15, 16, 17, 15, 16, 15, 17, 14, 17, 17, 14, 14, 14, 16, 15, 16, 15, 14, 14, 16, 16, 15, 14, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 571 200 [15, 15, 14, 19, 14, 16, 16, 17, 16, 17, 16, 16, 16, 16, 16, 17, 16, 15, 16, 16, 14, 18, 15, 15, 16, 15, 15, 15, 16, 16, 15, 15, 15, 17, 14, 16, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 571 240 [15, 15, 14, 15, 14, 19, 16, 14, 15, 18, 16, 15, 14, 14, 16, 17, 17, 20, 14, 15, 16, 15, 16, 17, 15, 16, 14, 18, 15, 16, 16, 17, 15, 15, 18, 17, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 571 280 [16, 15, 16, 14, 17, 18, 18, 15, 15, 16, 19, 16, 15, 16, 16, 14, 16, 15, 15, 16, 15, 15, 14, 15, 17, 16, 15, 16, 15, 15, 16, 14, 14, 16, 15, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 571 320 [15, 17, 15, 15, 14, 15, 16, 14, 16, 20, 15, 16, 19, 17, 17, 16, 15, 16, 18, 16, 16, 17, 15, 16, 17, 16, 16, 17, 15, 15, 17, 16, 16, 17, 15, 19, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 571 360 [16, 16, 16, 15, 14, 15, 16, 15, 16, 17, 16, 18, 14, 16, 17, 16, 15, 17, 16, 15, 15, 15, 17, 15, 16, 15, 19, 17, 15, 17, 15, 17, 17, 19, 16, 16, 18, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 571 400 [17, 17, 18, 16, 15, 15, 15, 15, 17, 14, 19, 16, 16, 16, 15, 17, 16, 16, 14, 14, 16, 15, 16, 15, 18, 17, 16, 15, 14, 15, 16, 15, 14, 14, 15, 15, 19, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 446
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 571 440 [16, 14, 18, 16, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 446 * 446 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 572
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 572 0 [16, 16, 16, 18, 16, 16, 17, 15, 14, 16, 16, 15, 17, 18, 15, 19, 16, 16, 15, 16, 14, 14, 16, 23, 16, 15, 16, 18, 18, 21, 15, 16, 18, 16, 19, 15, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 572 40 [17, 16, 15, 21, 16, 15, 14, 14, 16, 16, 16, 17, 15, 17, 16, 15, 14, 15, 16, 15, 16, 17, 15, 17, 15, 14, 18, 17, 14, 14, 17, 14, 15, 17, 18, 19, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 572 80 [15, 17, 17, 16, 16, 18, 13, 14, 19, 16, 14, 15, 15, 15, 18, 16, 17, 14, 17, 18, 18, 15, 15, 15, 15, 17, 17, 15, 15, 17, 17, 15, 15, 18, 15, 15, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 572 120 [15, 15, 20, 14, 16, 17, 17, 15, 16, 16, 17, 16, 16, 15, 16, 16, 15, 14, 18, 15, 17, 16, 17, 19, 17, 15, 16, 14, 15, 16, 15, 17, 15, 20, 16, 16, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 572 160 [15, 18, 17, 16, 14, 15, 15, 16, 14, 18, 15, 17, 16, 17, 18, 17, 15, 16, 15, 18, 19, 14, 19, 17, 17, 15, 15, 15, 15, 17, 14, 20, 18, 17, 14, 16, 18, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 572 200 [14, 18, 16, 17, 16, 16, 15, 17, 16, 15, 15, 16, 20, 15, 15, 15, 16, 16, 14, 15, 18, 18, 17, 15, 15, 16, 16, 17, 14, 15, 16, 14, 18, 15, 15, 15, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 572 240 [15, 16, 16, 14, 18, 15, 15, 14, 18, 17, 15, 15, 15, 15, 16, 17, 16, 18, 17, 17, 16, 16, 15, 15, 15, 16, 16, 15, 17, 13, 17, 15, 16, 14, 16, 17, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 572 280 [14, 18, 17, 15, 19, 16, 16, 16, 16, 15, 16, 15, 17, 21, 17, 15, 15, 15, 16, 19, 18, 16, 16, 14, 15, 16, 19, 16, 15, 18, 16, 17, 15, 15, 14, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 572 320 [14, 15, 14, 16, 15, 16, 15, 18, 17, 19, 15, 16, 16, 15, 15, 16, 17, 16, 15, 16, 18, 15, 17, 15, 17, 19, 15, 17, 15, 15, 17, 16, 16, 15, 19, 14, 15, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 572 360 [18, 16, 16, 15, 15, 15, 18, 14, 18, 14, 17, 17, 16, 15, 16, 18, 17, 14, 16, 15, 15, 16, 18, 16, 15, 16, 17, 18, 17, 19, 16, 14, 13, 16, 17, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 572 400 [18, 16, 16, 17, 15, 17, 15, 15, 15, 19, 15, 16, 15, 16, 15, 15, 15, 14, 15, 15, 15, 16, 16, 15, 15, 17, 14, 16, 18, 17, 14, 15, 15, 17, 17, 16, 17, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 444
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 572 440 [15, 16, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 444 * 444 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 573
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 573 0 [17, 16, 16, 16, 16, 15, 15, 16, 15, 15, 15, 16, 16, 17, 15, 14, 17, 15, 15, 15, 16, 14, 16, 16, 16, 14, 16, 17, 15, 16, 16, 15, 15, 16, 16, 15, 13, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 573 40 [16, 15, 16, 15, 16, 16, 15, 17, 15, 16, 17, 16, 15, 15, 16, 16, 15, 15, 16, 18, 18, 15, 15, 16, 15, 14, 16, 16, 17, 16, 17, 17, 17, 16, 17, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 573 80 [17, 17, 15, 15, 16, 16, 16, 16, 14, 17, 16, 14, 15, 15, 15, 16, 17, 14, 16, 16, 13, 16, 17, 16, 16, 15, 17, 14, 17, 17, 14, 17, 15, 17, 14, 16, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 573 120 [16, 16, 14, 14, 16, 19, 14, 19, 15, 16, 15, 15, 15, 16, 15, 14, 15, 14, 17, 17, 18, 15, 14, 16, 15, 15, 14, 16, 15, 17, 15, 15, 16, 14, 15, 16, 16, 14, 13, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 573 160 [16, 15, 16, 18, 15, 16, 15, 16, 14, 15, 17, 15, 16, 17, 16, 15, 16, 17, 16, 13, 16, 18, 15, 16, 15, 17, 20, 18, 17, 15, 20, 15, 16, 15, 16, 16, 15, 16, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 573 200 [15, 16, 16, 16, 19, 15, 17, 15, 13, 15, 15, 15, 16, 18, 14, 16, 18, 16, 14, 14, 15, 16, 14, 18, 17, 16, 17, 16, 15, 14, 15, 15, 15, 16, 15, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 573 240 [15, 15, 14, 18, 15, 17, 16, 15, 16, 17, 15, 16, 17, 17, 16, 16, 15, 16, 14, 14, 18, 15, 15, 15, 15, 16, 17, 17, 14, 14, 17, 17, 16, 16, 14, 16, 19, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 573 280 [15, 15, 16, 14, 16, 17, 15, 17, 15, 21, 15, 17, 14, 16, 19, 17, 16, 16, 16, 17, 15, 16, 15, 16, 16, 14, 15, 19, 15, 14, 17, 15, 16, 16, 16, 16, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 573 320 [14, 15, 17, 16, 16, 15, 16, 14, 17, 15, 17, 17, 15, 15, 15, 15, 17, 16, 16, 15, 18, 16, 17, 18, 14, 15, 17, 15, 16, 17, 18, 16, 14, 14, 16, 19, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 573 360 [15, 17, 15, 14, 16, 15, 15, 15, 15, 16, 15, 16, 15, 16, 14, 15, 16, 16, 15, 15, 15, 15, 16, 16, 15, 14, 17, 14, 15, 17, 19, 14, 15, 15, 17, 17, 15, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 573 400 [15, 15, 14, 15, 16, 16, 16, 15, 17, 19, 15, 16, 14, 15, 15, 16, 16, 15, 15, 16, 16, 16, 19, 15, 15, 16, 15, 18, 16, 19, 15, 16, 17, 16, 16, 14, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 443
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 573 440 [15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 443 * 443 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
