import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL41 : List Nat := [605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615]

set_option maxHeartbeats 0 in
theorem rowsOK41 : ∀ t ∈ rowsL41, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 605
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 605 0 [17, 14, 16, 16, 15, 14, 15, 16, 16, 16, 15, 15, 17, 18, 15, 16, 15, 17, 16, 16, 15, 17, 15, 16, 17, 15, 16, 19, 14, 17, 16, 16, 15, 16, 17, 15, 16, 20, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 605 40 [17, 16, 16, 16, 17, 16, 17, 16, 14, 19, 16, 14, 16, 18, 16, 16, 13, 18, 16, 14, 15, 14, 14, 16, 17, 15, 16, 15, 16, 15, 17, 14, 14, 16, 14, 15, 18, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 605 80 [16, 16, 18, 14, 15, 18, 15, 18, 16, 15, 15, 15, 16, 15, 17, 16, 18, 16, 17, 16, 16, 16, 15, 16, 14, 17, 15, 17, 14, 15, 19, 17, 13, 15, 17, 14, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 605 120 [14, 15, 14, 16, 17, 15, 17, 15, 17, 14, 18, 17, 17, 14, 15, 16, 16, 15, 15, 15, 15, 18, 14, 16, 15, 16, 16, 16, 15, 16, 15, 16, 15, 17, 17, 14, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 605 160 [16, 15, 15, 16, 16, 17, 16, 15, 18, 15, 13, 15, 14, 14, 17, 17, 16, 15, 14, 16, 16, 15, 14, 15, 17, 14, 18, 15, 14, 19, 15, 15, 15, 15, 15, 15, 14, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 605 200 [15, 20, 19, 18, 15, 16, 21, 17, 15, 15, 17, 16, 18, 16, 16, 15, 17, 15, 16, 15, 15, 15, 14, 17, 16, 16, 15, 17, 15, 17, 15, 15, 16, 16, 15, 15, 15, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 605 240 [15, 16, 15, 15, 14, 15, 15, 16, 16, 15, 17, 15, 18, 18, 15, 18, 16, 17, 17, 15, 15, 17, 16, 19, 14, 17, 15, 14, 18, 17, 15, 20, 14, 17, 17, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 605 280 [15, 16, 18, 15, 18, 15, 17, 16, 16, 16, 15, 16, 14, 16, 15, 14, 17, 15, 16, 16, 14, 15, 15, 16, 16, 14, 14, 14, 16, 15, 15, 15, 15, 17, 17, 15, 18, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 605 320 [16, 15, 17, 13, 17, 16, 15, 15, 15, 16, 18, 15, 16, 16, 16, 16, 15, 16, 15, 17, 15, 15, 16, 16, 14, 18, 15, 18, 17, 16, 17, 15, 16, 16, 15, 15, 15, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 398
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 605 360 [17, 16, 15, 17, 14, 15, 16, 14, 15, 17, 15, 16, 15, 15, 18, 17, 14, 13, 15, 14, 16, 15, 16, 16, 14, 16, 16, 14, 16, 17, 16, 15, 16, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 398 * 398 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 606
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 606 0 [14, 16, 15, 20, 19, 16, 16, 19, 16, 15, 15, 16, 16, 16, 16, 16, 16, 15, 14, 15, 15, 15, 17, 16, 15, 16, 16, 16, 15, 15, 16, 16, 16, 16, 15, 18, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 606 40 [17, 16, 16, 14, 17, 15, 18, 16, 16, 15, 15, 16, 16, 16, 15, 17, 15, 16, 19, 19, 16, 15, 14, 15, 16, 19, 14, 16, 15, 16, 20, 13, 15, 15, 16, 15, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 606 80 [16, 15, 15, 19, 16, 14, 16, 18, 15, 14, 17, 16, 17, 17, 15, 15, 17, 15, 14, 15, 15, 16, 20, 17, 14, 18, 18, 17, 19, 16, 15, 15, 15, 15, 16, 15, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 606 120 [17, 15, 14, 14, 15, 16, 18, 15, 15, 15, 18, 16, 15, 15, 16, 17, 16, 16, 15, 16, 15, 15, 16, 17, 19, 15, 17, 16, 16, 14, 16, 15, 17, 16, 15, 14, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 606 160 [15, 15, 17, 15, 15, 15, 18, 15, 16, 15, 18, 17, 16, 16, 16, 17, 15, 16, 14, 16, 19, 15, 16, 15, 18, 17, 15, 16, 15, 16, 14, 19, 14, 16, 19, 16, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 606 200 [16, 17, 16, 15, 15, 18, 17, 14, 15, 16, 14, 15, 14, 18, 15, 14, 14, 14, 18, 15, 16, 16, 14, 21, 15, 16, 18, 15, 16, 18, 15, 17, 16, 16, 15, 15, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 606 240 [17, 16, 15, 15, 15, 15, 15, 16, 16, 16, 16, 15, 17, 14, 13, 15, 15, 16, 15, 16, 17, 15, 16, 15, 15, 15, 15, 14, 14, 15, 19, 15, 15, 15, 17, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 606 280 [17, 13, 19, 15, 17, 16, 17, 16, 16, 15, 15, 16, 16, 15, 15, 14, 16, 16, 15, 16, 15, 17, 15, 16, 16, 15, 16, 16, 15, 20, 15, 15, 14, 15, 15, 15, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 606 320 [16, 16, 16, 16, 19, 16, 16, 15, 15, 15, 17, 17, 14, 15, 16, 18, 16, 16, 15, 15, 16, 15, 18, 17, 17, 15, 17, 20, 15, 17, 17, 16, 15, 17, 15, 16, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 397
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 606 360 [15, 16, 16, 15, 16, 16, 15, 16, 18, 17, 15, 15, 15, 14, 16, 14, 13, 18, 16, 17, 16, 15, 17, 14, 15, 17, 16, 17, 15, 20, 17, 17, 16, 16, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 397 * 397 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 607
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 607 0 [17, 15, 19, 17, 16, 19, 15, 16, 16, 17, 16, 14, 17, 18, 16, 16, 15, 14, 16, 15, 16, 13, 15, 16, 15, 15, 16, 16, 15, 15, 17, 15, 15, 18, 15, 15, 15, 17, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 607 40 [15, 16, 18, 16, 16, 14, 18, 16, 16, 14, 14, 15, 14, 15, 16, 14, 15, 14, 16, 16, 15, 17, 15, 15, 19, 18, 19, 22, 15, 17, 14, 17, 14, 14, 15, 17, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 607 80 [17, 18, 17, 15, 17, 15, 15, 14, 16, 15, 15, 16, 18, 16, 15, 17, 18, 15, 16, 15, 14, 14, 18, 15, 15, 15, 14, 16, 16, 15, 15, 15, 16, 14, 16, 17, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 607 120 [16, 15, 17, 15, 15, 15, 15, 19, 15, 15, 16, 15, 17, 19, 16, 16, 14, 19, 16, 15, 17, 16, 16, 16, 16, 17, 15, 19, 13, 15, 15, 15, 16, 17, 16, 15, 16, 18, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 607 160 [18, 15, 14, 15, 15, 18, 17, 14, 17, 16, 18, 17, 17, 17, 15, 16, 16, 14, 19, 17, 18, 15, 16, 18, 17, 16, 15, 16, 18, 17, 16, 17, 16, 16, 17, 16, 15, 21, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 607 200 [15, 16, 16, 15, 15, 14, 15, 17, 14, 16, 17, 15, 16, 15, 19, 14, 17, 14, 16, 15, 15, 15, 16, 16, 14, 16, 18, 14, 14, 17, 16, 15, 19, 16, 15, 15, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 607 240 [15, 16, 19, 16, 15, 16, 16, 19, 15, 16, 15, 14, 18, 15, 15, 15, 18, 15, 15, 16, 16, 14, 16, 18, 17, 15, 15, 14, 16, 16, 15, 16, 15, 17, 15, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 607 280 [16, 16, 19, 18, 14, 16, 15, 17, 14, 15, 16, 17, 19, 14, 16, 17, 14, 15, 17, 16, 18, 18, 16, 15, 17, 18, 16, 17, 17, 16, 17, 14, 15, 16, 15, 15, 14, 15, 21, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 607 320 [18, 16, 17, 15, 18, 16, 16, 17, 15, 18, 15, 15, 15, 15, 15, 16, 15, 15, 15, 15, 15, 16, 19, 16, 16, 14, 17, 15, 15, 16, 15, 16, 17, 15, 15, 15, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 395
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 607 360 [15, 19, 14, 19, 16, 15, 16, 14, 16, 16, 14, 19, 16, 16, 17, 17, 16, 16, 16, 15, 15, 16, 14, 14, 16, 18, 15, 15, 16, 14, 16, 15, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 395 * 395 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 608
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 608 0 [15, 16, 15, 15, 17, 14, 15, 15, 18, 18, 16, 15, 17, 16, 17, 14, 17, 16, 16, 17, 16, 17, 15, 13, 15, 17, 16, 16, 14, 17, 15, 17, 16, 15, 17, 16, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 608 40 [16, 16, 19, 17, 16, 17, 15, 16, 15, 14, 15, 16, 17, 16, 16, 15, 19, 17, 18, 15, 17, 14, 17, 14, 16, 15, 14, 15, 18, 17, 15, 15, 16, 15, 16, 17, 14, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 608 80 [15, 14, 17, 15, 15, 16, 17, 17, 16, 15, 16, 17, 16, 15, 14, 15, 17, 16, 16, 15, 16, 15, 16, 16, 15, 17, 15, 16, 17, 15, 14, 17, 15, 14, 17, 17, 14, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 608 120 [15, 17, 17, 16, 15, 16, 15, 15, 15, 17, 16, 16, 15, 18, 18, 16, 18, 18, 16, 16, 15, 15, 18, 16, 16, 16, 15, 18, 17, 16, 16, 14, 16, 14, 15, 15, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 608 160 [15, 15, 17, 16, 16, 16, 18, 16, 14, 17, 17, 15, 16, 18, 18, 18, 16, 16, 14, 15, 15, 17, 16, 15, 18, 14, 15, 16, 15, 14, 16, 16, 16, 16, 16, 15, 15, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 608 200 [15, 16, 18, 15, 16, 14, 20, 16, 16, 15, 14, 16, 13, 16, 16, 16, 15, 16, 19, 16, 17, 15, 16, 16, 18, 15, 15, 15, 17, 14, 17, 17, 16, 17, 16, 16, 17, 20, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 608 240 [16, 15, 15, 16, 17, 17, 16, 17, 15, 15, 16, 17, 15, 16, 15, 15, 15, 14, 16, 15, 16, 15, 17, 17, 15, 16, 16, 14, 17, 17, 15, 14, 15, 14, 17, 20, 17, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 608 280 [16, 16, 16, 19, 17, 17, 14, 16, 15, 16, 13, 16, 17, 15, 19, 16, 18, 16, 15, 17, 15, 15, 17, 16, 16, 16, 18, 15, 17, 20, 14, 14, 16, 15, 18, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 608 320 [17, 14, 15, 16, 16, 15, 17, 15, 16, 15, 16, 16, 16, 15, 15, 15, 15, 13, 14, 15, 17, 15, 17, 16, 14, 16, 16, 14, 16, 14, 16, 15, 16, 17, 15, 16, 14, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 394
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 608 360 [15, 14, 16, 15, 15, 17, 14, 16, 14, 18, 15, 16, 16, 16, 18, 16, 16, 17, 15, 15, 17, 16, 17, 16, 17, 15, 15, 15, 15, 14, 17, 14, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 394 * 394 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 609
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 609 0 [16, 17, 19, 16, 16, 15, 16, 17, 15, 15, 18, 15, 15, 15, 16, 14, 14, 15, 15, 15, 17, 16, 16, 14, 15, 18, 17, 15, 16, 17, 16, 15, 17, 17, 16, 17, 18, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 609 40 [15, 17, 17, 16, 14, 18, 16, 16, 14, 14, 17, 18, 14, 17, 16, 16, 15, 16, 19, 21, 17, 16, 14, 18, 15, 15, 14, 15, 16, 16, 16, 17, 15, 17, 19, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 609 80 [15, 15, 17, 18, 15, 17, 15, 16, 14, 14, 17, 16, 14, 15, 15, 13, 17, 16, 17, 20, 16, 16, 18, 16, 15, 17, 15, 15, 18, 17, 15, 19, 18, 16, 15, 17, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 609 120 [17, 16, 14, 16, 15, 16, 17, 13, 15, 19, 16, 16, 17, 17, 18, 16, 17, 15, 15, 16, 16, 15, 17, 17, 18, 15, 16, 15, 15, 18, 15, 15, 15, 14, 15, 15, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 609 160 [15, 14, 15, 17, 15, 14, 15, 15, 14, 16, 15, 15, 20, 16, 16, 19, 15, 15, 15, 14, 20, 15, 16, 17, 15, 18, 17, 15, 14, 15, 19, 16, 15, 15, 14, 17, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 609 200 [15, 15, 15, 19, 16, 16, 16, 16, 15, 15, 15, 15, 19, 16, 18, 16, 16, 15, 17, 16, 16, 15, 16, 15, 17, 15, 18, 15, 15, 15, 20, 16, 17, 17, 18, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 609 240 [15, 14, 16, 16, 15, 17, 15, 15, 15, 15, 15, 15, 16, 14, 16, 17, 17, 16, 19, 18, 15, 17, 15, 17, 18, 16, 18, 15, 16, 16, 16, 15, 16, 17, 17, 15, 18, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 609 280 [18, 16, 17, 17, 14, 17, 15, 14, 14, 15, 17, 17, 15, 15, 15, 16, 15, 15, 16, 14, 15, 19, 14, 16, 16, 15, 14, 17, 16, 14, 15, 15, 19, 15, 17, 15, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 609 320 [15, 15, 15, 15, 18, 16, 15, 15, 13, 16, 17, 15, 14, 14, 19, 15, 18, 17, 14, 15, 16, 16, 17, 18, 14, 16, 15, 16, 16, 16, 15, 14, 16, 16, 16, 15, 18, 15, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 392
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 609 360 [15, 16, 15, 18, 15, 19, 14, 15, 16, 17, 14, 15, 16, 17, 17, 15, 15, 17, 16, 15, 18, 16, 17, 15, 15, 15, 16, 16, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 392 * 392 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 610
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 610 0 [19, 17, 15, 16, 15, 17, 15, 14, 17, 17, 15, 16, 16, 17, 17, 16, 14, 14, 19, 16, 14, 15, 15, 19, 19, 16, 14, 15, 15, 16, 18, 16, 18, 16, 17, 17, 16, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 610 40 [16, 14, 16, 17, 16, 13, 16, 16, 17, 17, 17, 14, 16, 15, 13, 14, 14, 16, 18, 16, 14, 16, 15, 15, 17, 15, 15, 16, 14, 15, 18, 17, 15, 15, 16, 15, 19, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 610 80 [16, 16, 17, 14, 15, 14, 17, 15, 16, 15, 16, 17, 17, 15, 16, 14, 16, 16, 15, 16, 15, 18, 18, 15, 17, 15, 16, 18, 15, 15, 15, 16, 16, 18, 15, 15, 14, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 610 120 [16, 14, 16, 14, 14, 17, 16, 16, 16, 17, 18, 17, 14, 16, 15, 17, 18, 22, 14, 16, 17, 16, 15, 16, 16, 16, 15, 17, 15, 14, 15, 15, 16, 15, 16, 17, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 182
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 610 160 [19, 16, 16, 14, 14, 16, 16, 16, 17, 18, 17, 15, 20, 15, 16, 14, 13, 17, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h182 : y < 183
    · obtain rfl : y = 182 := by omega
      exact good_of_flags (n := 16) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h183 : y < 223
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 610 183 [17, 15, 15, 16, 16, 15, 15, 15, 14, 21, 15, 15, 16, 15, 17, 15, 14, 15, 17, 15, 15, 15, 17, 19, 16, 16, 16, 20, 14, 17, 18, 17, 17, 15, 15, 17, 18, 16, 19, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h223 : y < 263
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 610 223 [16, 16, 15, 16, 15, 14, 15, 15, 16, 16, 16, 15, 16, 15, 14, 18, 15, 14, 15, 17, 16, 15, 14, 16, 15, 14, 15, 17, 14, 16, 16, 15, 15, 15, 19, 17, 18, 14, 19, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h263 : y < 303
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 610 263 [14, 15, 16, 15, 15, 15, 16, 15, 18, 18, 16, 17, 17, 17, 16, 15, 16, 18, 15, 17, 17, 18, 14, 17, 17, 14, 15, 16, 16, 17, 14, 15, 17, 20, 18, 15, 15, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h303 : y < 343
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 610 303 [15, 15, 17, 16, 17, 16, 15, 15, 14, 13, 14, 18, 17, 15, 14, 15, 16, 16, 14, 16, 17, 14, 16, 16, 16, 16, 14, 17, 16, 15, 15, 16, 16, 20, 16, 17, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h343 : y < 383
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 610 343 [17, 15, 17, 17, 14, 16, 16, 15, 17, 19, 16, 15, 16, 14, 15, 15, 13, 16, 16, 15, 18, 14, 15, 15, 16, 16, 15, 16, 14, 16, 15, 15, 16, 15, 16, 15, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h383 : y < 391
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 610 383 [16, 17, 15, 14, 17, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 391 * 391 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 611
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 611 0 [14, 16, 16, 15, 15, 16, 15, 17, 15, 16, 14, 15, 16, 15, 17, 16, 14, 14, 16, 15, 15, 16, 15, 16, 16, 16, 19, 15, 15, 17, 21, 15, 16, 15, 14, 15, 18, 21, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 611 40 [17, 17, 17, 16, 18, 16, 15, 17, 15, 15, 16, 15, 14, 15, 15, 15, 16, 18, 16, 17, 15, 17, 17, 17, 16, 14, 15, 16, 15, 14, 15, 15, 15, 18, 15, 19, 18, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 611 80 [16, 17, 16, 16, 14, 15, 17, 16, 16, 14, 16, 15, 15, 17, 16, 14, 16, 16, 15, 15, 16, 14, 17, 17, 14, 15, 18, 16, 17, 16, 16, 17, 15, 14, 15, 15, 14, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 611 120 [17, 14, 15, 15, 16, 15, 15, 15, 17, 17, 16, 16, 15, 15, 15, 16, 15, 15, 15, 18, 15, 18, 17, 16, 16, 16, 17, 26, 16, 16, 15, 18, 14, 17, 16, 18, 18, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 611 160 [15, 19, 16, 17, 15, 15, 16, 14, 14, 15, 15, 17, 15, 16, 15, 15, 16, 17, 14, 16, 14, 18, 15, 17, 15, 16, 15, 15, 15, 15, 17, 15, 16, 15, 16, 16, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 611 200 [15, 15, 16, 18, 15, 16, 15, 15, 16, 15, 18, 14, 16, 16, 16, 18, 15, 14, 15, 16, 16, 18, 16, 15, 17, 15, 13, 15, 17, 14, 18, 16, 15, 15, 16, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 611 240 [15, 16, 17, 15, 14, 15, 15, 16, 17, 14, 17, 18, 16, 17, 16, 15, 14, 14, 17, 15, 17, 16, 15, 16, 17, 15, 16, 16, 16, 17, 15, 15, 15, 17, 16, 15, 20, 14, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 611 280 [17, 15, 16, 20, 16, 15, 15, 17, 16, 15, 15, 20, 16, 16, 14, 15, 16, 14, 15, 14, 17, 16, 18, 16, 15, 16, 16, 15, 16, 15, 16, 16, 16, 14, 16, 15, 14, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 611 320 [15, 17, 17, 15, 16, 15, 15, 17, 16, 18, 16, 16, 14, 15, 16, 15, 16, 17, 15, 15, 16, 15, 14, 15, 16, 15, 16, 17, 14, 14, 15, 14, 18, 16, 16, 17, 16, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 389
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 611 360 [15, 14, 14, 15, 16, 16, 14, 16, 19, 19, 14, 15, 14, 17, 17, 17, 17, 16, 15, 15, 20, 14, 16, 15, 15, 17, 17, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 389 * 389 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 612
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 612 0 [15, 16, 14, 16, 19, 14, 16, 15, 15, 16, 15, 16, 16, 16, 19, 14, 17, 14, 15, 15, 15, 14, 15, 13, 14, 15, 18, 15, 18, 15, 16, 15, 14, 14, 15, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 612 40 [14, 15, 15, 15, 15, 17, 15, 15, 16, 16, 15, 17, 15, 15, 16, 16, 15, 15, 16, 16, 18, 18, 17, 17, 16, 15, 14, 15, 18, 16, 16, 15, 17, 15, 17, 17, 14, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 612 80 [15, 15, 14, 14, 15, 17, 19, 14, 15, 16, 14, 17, 17, 14, 14, 16, 20, 16, 19, 16, 15, 16, 15, 15, 18, 15, 16, 15, 17, 15, 14, 16, 16, 16, 18, 18, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 612 120 [14, 18, 18, 16, 15, 16, 17, 15, 16, 16, 18, 16, 14, 14, 16, 17, 16, 14, 15, 15, 16, 16, 17, 15, 13, 14, 16, 15, 16, 18, 16, 14, 17, 16, 15, 15, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 612 160 [14, 16, 18, 14, 17, 15, 15, 16, 15, 15, 18, 15, 17, 15, 16, 17, 17, 15, 14, 19, 17, 16, 16, 16, 16, 15, 16, 15, 14, 17, 16, 16, 17, 15, 15, 14, 17, 18, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 612 200 [16, 16, 15, 15, 14, 15, 14, 15, 18, 15, 15, 15, 14, 15, 16, 15, 16, 14, 15, 16, 16, 13, 15, 17, 15, 16, 15, 15, 16, 14, 17, 18, 16, 15, 15, 15, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 612 240 [16, 16, 16, 16, 16, 18, 14, 16, 16, 16, 14, 16, 16, 16, 14, 16, 14, 14, 15, 15, 17, 15, 15, 19, 15, 16, 16, 15, 16, 15, 16, 14, 14, 16, 18, 16, 14, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 612 280 [17, 15, 14, 15, 16, 17, 16, 17, 15, 16, 15, 16, 21, 15, 16, 14, 19, 18, 16, 15, 14, 15, 15, 14, 17, 15, 16, 15, 16, 16, 15, 15, 16, 18, 15, 16, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 612 320 [16, 16, 18, 15, 18, 14, 16, 15, 15, 18, 16, 17, 14, 16, 13, 15, 17, 14, 15, 15, 15, 16, 16, 17, 16, 15, 15, 16, 20, 14, 14, 15, 16, 17, 15, 15, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 387
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 612 360 [17, 17, 15, 16, 14, 19, 17, 15, 15, 15, 14, 15, 14, 20, 15, 16, 14, 15, 14, 15, 16, 14, 15, 17, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 387 * 387 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 613
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 613 0 [19, 15, 16, 16, 16, 17, 15, 15, 19, 16, 18, 16, 15, 17, 15, 16, 17, 15, 15, 16, 16, 15, 14, 14, 16, 18, 15, 14, 16, 16, 17, 16, 15, 15, 15, 14, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 613 40 [14, 17, 17, 16, 15, 13, 18, 16, 16, 15, 17, 16, 16, 16, 16, 16, 17, 15, 18, 17, 15, 16, 16, 15, 16, 16, 15, 16, 16, 18, 17, 15, 15, 17, 15, 16, 16, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 613 80 [16, 16, 14, 17, 19, 15, 15, 18, 18, 15, 16, 15, 17, 15, 15, 16, 21, 16, 16, 14, 14, 15, 15, 16, 15, 14, 14, 18, 15, 18, 15, 15, 17, 17, 17, 16, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 613 120 [14, 14, 19, 18, 16, 19, 18, 17, 20, 16, 17, 16, 15, 15, 16, 16, 15, 17, 14, 15, 16, 16, 18, 15, 14, 14, 14, 17, 16, 14, 15, 17, 15, 14, 15, 15, 16, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 613 160 [16, 17, 14, 16, 17, 15, 14, 19, 18, 18, 16, 16, 16, 16, 15, 16, 16, 15, 17, 14, 19, 16, 15, 15, 15, 15, 18, 15, 17, 15, 15, 16, 16, 18, 16, 15, 16, 15, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 613 200 [13, 16, 15, 16, 17, 15, 15, 15, 17, 14, 15, 15, 16, 17, 16, 14, 17, 14, 24, 16, 14, 16, 15, 14, 17, 16, 21, 17, 14, 16, 15, 15, 14, 16, 16, 18, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 613 240 [16, 15, 17, 16, 17, 16, 17, 16, 17, 16, 14, 17, 17, 15, 17, 16, 16, 16, 15, 17, 14, 13, 17, 17, 16, 14, 16, 16, 15, 15, 16, 15, 15, 17, 16, 17, 20, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 613 280 [16, 15, 14, 17, 15, 17, 15, 16, 16, 15, 18, 16, 15, 16, 16, 16, 15, 16, 16, 17, 18, 21, 15, 20, 17, 17, 16, 14, 19, 16, 16, 14, 16, 16, 16, 20, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 613 320 [21, 16, 15, 16, 16, 16, 16, 14, 18, 15, 16, 18, 14, 16, 15, 16, 16, 14, 15, 17, 17, 15, 17, 15, 15, 14, 15, 16, 16, 14, 16, 15, 15, 14, 15, 15, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 386
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 613 360 [16, 21, 16, 16, 16, 16, 18, 16, 15, 16, 16, 17, 16, 15, 15, 15, 18, 15, 14, 16, 16, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 386 * 386 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 614
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 614 0 [17, 16, 17, 18, 15, 15, 15, 20, 16, 15, 17, 17, 18, 17, 16, 16, 15, 17, 16, 16, 16, 16, 14, 17, 15, 15, 16, 20, 15, 16, 16, 16, 17, 15, 16, 17, 14, 15, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 614 40 [16, 15, 17, 17, 17, 15, 18, 21, 15, 16, 15, 14, 15, 16, 16, 16, 16, 16, 19, 17, 19, 16, 16, 15, 17, 16, 16, 17, 15, 15, 16, 14, 16, 15, 16, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 614 80 [17, 14, 16, 15, 15, 16, 16, 18, 16, 14, 15, 16, 16, 17, 14, 14, 18, 15, 15, 16, 15, 15, 15, 16, 15, 15, 16, 16, 18, 16, 15, 16, 15, 18, 16, 17, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 614 120 [15, 15, 13, 15, 16, 16, 15, 15, 15, 18, 16, 14, 14, 16, 17, 19, 16, 15, 16, 17, 15, 20, 14, 19, 20, 15, 14, 16, 16, 15, 17, 17, 15, 17, 16, 14, 14, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 614 160 [15, 15, 16, 15, 16, 18, 15, 16, 17, 15, 14, 16, 19, 14, 15, 18, 14, 16, 15, 17, 16, 18, 17, 16, 15, 19, 17, 18, 15, 15, 19, 19, 15, 14, 16, 15, 17, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 614 200 [15, 16, 16, 15, 16, 17, 15, 13, 14, 16, 14, 15, 14, 16, 16, 16, 14, 17, 17, 16, 16, 16, 17, 15, 16, 23, 14, 15, 17, 15, 18, 18, 15, 15, 14, 16, 18, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 614 240 [16, 16, 14, 16, 16, 16, 16, 16, 18, 14, 16, 15, 17, 14, 14, 16, 15, 15, 16, 16, 15, 16, 16, 15, 17, 16, 16, 19, 14, 15, 16, 13, 17, 16, 15, 17, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 614 280 [15, 17, 16, 16, 19, 15, 16, 15, 16, 17, 16, 19, 17, 16, 15, 15, 15, 17, 14, 14, 15, 15, 18, 14, 16, 15, 14, 15, 16, 17, 14, 17, 15, 16, 16, 16, 14, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 614 320 [17, 15, 15, 15, 16, 15, 15, 16, 18, 14, 15, 16, 16, 16, 16, 18, 16, 16, 14, 14, 21, 15, 14, 17, 14, 16, 15, 16, 16, 15, 14, 15, 15, 17, 16, 18, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 384
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 614 360 [16, 16, 18, 16, 15, 18, 15, 16, 17, 16, 18, 16, 14, 17, 17, 15, 15, 16, 14, 15, 18, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 384 * 384 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 615
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 615 0 [18, 16, 14, 16, 15, 19, 18, 16, 14, 16, 14, 15, 15, 14, 15, 17, 15, 17, 16, 16, 17, 15, 14, 15, 17, 18, 16, 15, 16, 16, 16, 16, 15, 15, 15, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 615 40 [15, 14, 18, 17, 15, 14, 19, 15, 15, 17, 15, 14, 15, 15, 17, 15, 14, 16, 18, 15, 13, 15, 14, 16, 16, 15, 16, 15, 17, 15, 18, 19, 15, 16, 15, 15, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 615 80 [15, 15, 17, 17, 15, 17, 15, 17, 17, 15, 16, 15, 15, 16, 17, 17, 17, 16, 18, 15, 16, 16, 15, 20, 15, 16, 16, 15, 17, 15, 16, 16, 16, 16, 16, 16, 17, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 615 120 [14, 14, 14, 14, 17, 19, 16, 16, 15, 17, 15, 15, 15, 15, 15, 15, 15, 16, 16, 17, 15, 17, 16, 16, 16, 16, 16, 16, 16, 15, 18, 16, 15, 16, 16, 14, 16, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 615 160 [15, 16, 15, 15, 17, 16, 17, 15, 16, 15, 14, 23, 15, 14, 14, 15, 15, 16, 17, 14, 16, 14, 14, 15, 14, 16, 18, 16, 17, 14, 16, 17, 16, 16, 18, 18, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 615 200 [15, 14, 16, 14, 16, 17, 15, 18, 17, 15, 18, 16, 16, 16, 16, 16, 16, 16, 16, 15, 15, 17, 15, 17, 16, 16, 19, 17, 16, 15, 15, 15, 15, 15, 14, 15, 17, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 615 240 [16, 17, 15, 14, 14, 15, 15, 18, 14, 17, 16, 15, 15, 17, 16, 14, 17, 15, 16, 17, 14, 15, 19, 16, 17, 15, 17, 18, 17, 15, 14, 15, 18, 17, 16, 16, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 615 280 [15, 17, 16, 14, 15, 15, 18, 15, 14, 16, 15, 16, 15, 15, 17, 17, 16, 19, 16, 16, 16, 15, 16, 15, 15, 17, 14, 15, 15, 16, 16, 18, 17, 17, 16, 17, 15, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 615 320 [19, 15, 15, 16, 17, 15, 15, 14, 15, 15, 15, 18, 15, 15, 15, 17, 16, 18, 15, 16, 16, 17, 15, 18, 17, 15, 14, 16, 14, 15, 15, 16, 15, 15, 16, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 383
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 615 360 [15, 17, 16, 16, 15, 15, 14, 15, 19, 18, 15, 16, 16, 15, 16, 16, 15, 14, 20, 14, 15, 20, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 383 * 383 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
