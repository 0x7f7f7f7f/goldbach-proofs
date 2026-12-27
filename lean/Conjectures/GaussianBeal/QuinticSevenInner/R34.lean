import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL34 : List Nat := [537, 538, 539, 540, 541, 542, 543, 544, 545]

set_option maxHeartbeats 0 in
theorem rowsOK34 : ∀ t ∈ rowsL34, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 537
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 0 [14, 15, 15, 15, 15, 14, 16, 15, 16, 17, 15, 16, 18, 16, 14, 18, 16, 15, 16, 15, 17, 15, 15, 16, 16, 17, 14, 15, 19, 14, 15, 16, 14, 17, 15, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 40 [17, 16, 16, 18, 14, 17, 16, 16, 15, 17, 17, 15, 17, 16, 16, 17, 16, 17, 15, 15, 17, 15, 15, 16, 16, 16, 16, 16, 16, 19, 15, 16, 16, 16, 15, 15, 18, 16, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 80 [17, 17, 19, 18, 16, 14, 15, 15, 19, 18, 16, 16, 15, 15, 17, 16, 15, 15, 16, 16, 14, 15, 18, 16, 15, 14, 16, 14, 15, 16, 17, 15, 16, 15, 16, 15, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 120 [15, 15, 15, 15, 15, 15, 15, 15, 14, 16, 18, 15, 14, 18, 17, 16, 15, 20, 14, 14, 16, 17, 15, 16, 18, 15, 16, 19, 15, 17, 17, 16, 16, 16, 16, 17, 15, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 160 [20, 16, 17, 15, 17, 16, 15, 14, 16, 15, 18, 15, 17, 15, 16, 15, 17, 14, 16, 17, 15, 15, 15, 14, 15, 15, 15, 16, 15, 16, 15, 17, 15, 15, 16, 14, 16, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 200 [18, 16, 17, 15, 15, 15, 16, 17, 17, 16, 14, 15, 18, 19, 15, 15, 16, 16, 15, 18, 16, 15, 15, 17, 16, 15, 14, 14, 16, 16, 17, 14, 15, 17, 16, 15, 15, 17, 13, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 240 [16, 15, 15, 18, 16, 15, 15, 17, 15, 15, 14, 15, 17, 15, 14, 16, 15, 16, 15, 17, 15, 21, 18, 17, 15, 16, 15, 17, 16, 15, 17, 15, 19, 15, 16, 15, 17, 18, 13, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 280 [14, 17, 15, 17, 17, 14, 17, 15, 14, 15, 16, 14, 16, 15, 16, 15, 14, 19, 15, 13, 20, 15, 15, 16, 15, 15, 17, 15, 16, 18, 15, 14, 15, 15, 14, 18, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 320 [16, 15, 14, 16, 17, 16, 15, 15, 17, 18, 17, 15, 16, 18, 16, 14, 17, 16, 16, 18, 14, 16, 16, 16, 17, 17, 16, 15, 15, 14, 15, 16, 15, 15, 15, 15, 16, 16, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 360 [13, 16, 15, 15, 15, 16, 16, 15, 14, 16, 17, 17, 15, 16, 15, 18, 15, 18, 15, 18, 15, 16, 13, 14, 16, 17, 14, 18, 16, 17, 16, 16, 16, 17, 17, 17, 17, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 400 [15, 15, 15, 15, 17, 15, 16, 15, 15, 16, 14, 17, 15, 15, 16, 15, 16, 17, 17, 17, 14, 14, 15, 15, 17, 16, 16, 17, 16, 14, 16, 17, 15, 14, 15, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 537 440 [17, 15, 15, 16, 14, 15, 16, 17, 15, 17, 15, 15, 17, 16, 15, 16, 14, 15, 16, 15, 18, 14, 16, 16, 17, 17, 19, 15, 16, 14, 17, 16, 17, 15, 15, 16, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 486
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 537 480 [16, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 486 * 486 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 538
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 0 [16, 18, 16, 14, 16, 15, 15, 16, 14, 15, 17, 15, 15, 16, 17, 18, 16, 16, 15, 15, 16, 15, 17, 16, 15, 15, 16, 15, 16, 17, 16, 18, 16, 16, 19, 17, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 40 [15, 17, 16, 17, 15, 15, 15, 17, 15, 15, 15, 16, 15, 16, 18, 15, 19, 15, 15, 16, 17, 16, 16, 16, 17, 16, 16, 14, 15, 16, 15, 19, 14, 17, 15, 16, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 80 [15, 16, 15, 17, 14, 15, 15, 15, 17, 16, 15, 16, 15, 17, 16, 14, 15, 16, 17, 17, 16, 15, 16, 16, 16, 16, 16, 15, 16, 17, 15, 15, 16, 15, 17, 14, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 120 [15, 14, 15, 16, 16, 14, 14, 16, 15, 15, 16, 16, 16, 15, 16, 15, 17, 16, 15, 15, 16, 16, 15, 15, 17, 14, 18, 14, 16, 16, 16, 16, 16, 16, 18, 15, 18, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 160 [18, 17, 16, 16, 15, 15, 14, 16, 15, 16, 20, 17, 16, 15, 14, 15, 14, 15, 16, 16, 16, 16, 16, 14, 16, 15, 16, 16, 14, 13, 17, 17, 15, 16, 17, 16, 17, 19, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 200 [17, 15, 16, 18, 14, 17, 15, 17, 16, 16, 16, 15, 19, 16, 16, 17, 17, 16, 15, 15, 17, 15, 17, 15, 15, 17, 15, 14, 16, 15, 16, 15, 17, 14, 17, 14, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 240 [16, 17, 15, 18, 18, 14, 15, 14, 15, 14, 15, 15, 15, 16, 15, 14, 17, 16, 17, 16, 17, 16, 15, 15, 15, 15, 17, 16, 17, 14, 17, 17, 17, 17, 18, 17, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 280 [16, 17, 17, 17, 15, 15, 16, 14, 14, 15, 17, 19, 15, 15, 14, 16, 15, 15, 16, 15, 15, 15, 15, 16, 15, 16, 16, 15, 16, 16, 14, 17, 14, 16, 15, 17, 16, 16, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 320 [14, 17, 14, 15, 15, 15, 17, 18, 15, 16, 14, 17, 16, 16, 18, 16, 17, 16, 14, 15, 17, 17, 16, 16, 22, 15, 16, 17, 15, 18, 15, 15, 17, 17, 17, 15, 14, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 360 [13, 16, 18, 14, 16, 17, 13, 16, 16, 20, 17, 17, 14, 16, 15, 16, 19, 16, 15, 15, 17, 14, 17, 16, 17, 16, 16, 18, 16, 14, 17, 15, 16, 15, 16, 17, 16, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 400 [16, 15, 15, 16, 14, 16, 17, 15, 17, 15, 15, 16, 15, 17, 15, 17, 14, 15, 17, 16, 16, 15, 19, 15, 17, 15, 15, 15, 16, 17, 16, 15, 15, 16, 19, 15, 14, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 538 440 [18, 18, 15, 17, 17, 15, 15, 15, 17, 16, 16, 15, 14, 17, 16, 16, 16, 15, 16, 18, 15, 17, 16, 15, 17, 16, 17, 15, 16, 15, 15, 20, 16, 15, 18, 16, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 485
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 538 480 [17, 17, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 485 * 485 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 539
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 0 [17, 17, 16, 16, 14, 16, 15, 15, 16, 16, 17, 15, 16, 16, 16, 15, 17, 17, 15, 15, 17, 17, 14, 15, 17, 15, 16, 15, 14, 15, 16, 16, 13, 15, 16, 18, 18, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 40 [15, 16, 19, 19, 16, 16, 15, 15, 15, 16, 17, 17, 15, 15, 14, 14, 14, 16, 18, 16, 15, 15, 15, 17, 18, 16, 14, 15, 15, 18, 15, 16, 17, 16, 18, 20, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 80 [15, 15, 18, 16, 15, 19, 15, 17, 16, 16, 17, 16, 15, 18, 15, 15, 15, 16, 15, 14, 17, 17, 15, 16, 16, 15, 15, 16, 15, 17, 16, 20, 16, 16, 19, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 120 [16, 17, 15, 17, 14, 17, 14, 14, 15, 15, 15, 16, 17, 16, 17, 16, 14, 16, 14, 15, 17, 17, 15, 16, 15, 14, 16, 15, 18, 16, 17, 16, 16, 16, 15, 15, 17, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 160 [16, 15, 15, 15, 17, 18, 16, 15, 16, 17, 16, 15, 15, 15, 17, 15, 16, 16, 13, 15, 17, 16, 16, 15, 15, 17, 17, 15, 17, 15, 15, 14, 19, 16, 16, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 200 [16, 15, 16, 18, 16, 16, 15, 17, 16, 17, 15, 15, 15, 15, 15, 16, 17, 16, 16, 14, 15, 16, 16, 16, 16, 15, 16, 17, 15, 15, 15, 16, 17, 16, 18, 17, 14, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 240 [14, 17, 17, 16, 13, 15, 15, 17, 14, 14, 15, 14, 15, 16, 16, 17, 17, 16, 15, 16, 14, 17, 17, 15, 16, 17, 16, 16, 15, 15, 16, 16, 16, 18, 15, 18, 16, 17, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 280 [18, 15, 15, 18, 20, 14, 16, 14, 17, 16, 16, 16, 16, 14, 17, 16, 18, 18, 17, 17, 15, 15, 15, 14, 19, 16, 16, 15, 17, 17, 14, 15, 16, 16, 16, 16, 16, 14, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 320 [15, 17, 16, 15, 19, 16, 18, 14, 16, 19, 17, 16, 17, 15, 16, 15, 15, 15, 17, 15, 17, 15, 17, 15, 16, 14, 17, 15, 16, 15, 18, 17, 15, 16, 15, 16, 17, 16, 13, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 360 [16, 14, 15, 17, 16, 15, 18, 15, 16, 16, 16, 15, 14, 14, 16, 22, 15, 19, 15, 15, 16, 16, 17, 16, 16, 14, 18, 17, 16, 15, 16, 17, 19, 17, 14, 16, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 400 [16, 17, 16, 17, 16, 16, 17, 19, 15, 16, 15, 18, 15, 15, 15, 16, 15, 17, 15, 18, 15, 15, 13, 16, 18, 17, 14, 15, 15, 17, 16, 14, 14, 15, 17, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 539 440 [16, 15, 18, 16, 16, 16, 15, 16, 16, 15, 19, 15, 16, 16, 16, 15, 16, 15, 15, 16, 15, 15, 16, 17, 15, 16, 16, 16, 16, 16, 15, 16, 14, 15, 16, 18, 15, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 484
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 539 480 [14, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 484 * 484 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 540
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 0 [19, 15, 17, 15, 14, 16, 15, 16, 17, 15, 15, 15, 17, 18, 17, 16, 14, 15, 15, 14, 16, 15, 14, 15, 15, 15, 16, 15, 15, 16, 14, 15, 17, 15, 18, 15, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 40 [15, 15, 17, 17, 15, 14, 16, 18, 16, 16, 17, 17, 17, 16, 16, 16, 16, 15, 17, 18, 15, 17, 17, 16, 16, 15, 16, 16, 18, 16, 16, 15, 15, 16, 17, 15, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 80 [16, 17, 17, 14, 16, 15, 16, 15, 16, 16, 15, 14, 14, 14, 16, 15, 15, 15, 14, 16, 15, 15, 17, 16, 18, 16, 14, 19, 18, 17, 17, 17, 19, 17, 16, 15, 16, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 120 [19, 15, 17, 14, 16, 16, 15, 17, 14, 17, 18, 16, 16, 15, 17, 16, 16, 16, 14, 15, 17, 15, 17, 17, 14, 15, 14, 14, 15, 15, 18, 14, 14, 14, 17, 15, 14, 16, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 160 [16, 15, 15, 16, 16, 15, 15, 15, 16, 15, 16, 14, 15, 17, 18, 18, 15, 14, 16, 17, 15, 15, 15, 16, 15, 18, 14, 14, 16, 17, 15, 22, 16, 16, 14, 15, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 200 [17, 18, 15, 18, 15, 15, 15, 16, 16, 16, 15, 15, 17, 15, 14, 15, 15, 15, 14, 17, 16, 16, 16, 16, 17, 15, 14, 15, 15, 20, 16, 17, 15, 17, 16, 16, 17, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 240 [17, 16, 17, 16, 17, 15, 16, 15, 15, 17, 16, 16, 15, 15, 18, 15, 18, 17, 19, 17, 14, 16, 16, 15, 16, 14, 13, 17, 15, 16, 15, 16, 16, 16, 15, 14, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 280 [16, 15, 14, 15, 15, 18, 15, 16, 17, 14, 16, 16, 15, 15, 15, 15, 15, 16, 15, 16, 17, 15, 15, 18, 17, 17, 15, 19, 15, 15, 17, 14, 16, 20, 15, 15, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 320 [16, 16, 16, 17, 16, 15, 15, 18, 16, 18, 15, 15, 15, 16, 16, 15, 16, 16, 17, 17, 14, 18, 15, 16, 17, 16, 17, 16, 15, 17, 15, 17, 16, 19, 14, 14, 17, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 360 [18, 16, 16, 16, 16, 16, 17, 14, 18, 15, 15, 19, 15, 16, 16, 16, 17, 16, 15, 14, 16, 14, 15, 15, 16, 16, 18, 15, 16, 17, 16, 17, 17, 14, 17, 18, 16, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 400 [16, 16, 15, 18, 15, 14, 15, 14, 15, 15, 15, 15, 16, 17, 17, 16, 15, 17, 17, 17, 14, 21, 16, 17, 15, 16, 18, 18, 16, 18, 15, 16, 17, 16, 16, 17, 17, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 540 440 [17, 15, 14, 15, 15, 15, 16, 15, 15, 14, 15, 15, 15, 16, 14, 14, 16, 14, 16, 19, 15, 15, 19, 17, 15, 15, 17, 18, 15, 15, 16, 14, 15, 16, 17, 16, 14, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 483
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 540 480 [18, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 483 * 483 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 541
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 0 [15, 16, 16, 18, 16, 16, 19, 13, 21, 18, 15, 15, 15, 16, 16, 14, 15, 16, 15, 15, 16, 14, 16, 18, 15, 16, 18, 14, 15, 15, 16, 15, 15, 16, 19, 16, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 40 [16, 18, 17, 15, 14, 15, 17, 16, 16, 17, 15, 16, 16, 14, 14, 20, 16, 17, 18, 19, 18, 14, 16, 18, 18, 15, 14, 17, 15, 16, 17, 15, 15, 19, 16, 17, 15, 16, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 80 [15, 17, 14, 16, 16, 16, 15, 15, 14, 15, 17, 19, 15, 16, 15, 14, 16, 15, 15, 18, 17, 15, 18, 20, 15, 16, 16, 16, 17, 17, 15, 15, 14, 16, 15, 15, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 120 [18, 15, 15, 15, 16, 15, 19, 15, 18, 19, 16, 17, 16, 15, 19, 16, 16, 15, 18, 15, 14, 16, 16, 15, 15, 17, 16, 16, 19, 16, 17, 14, 15, 19, 17, 14, 13, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 160 [15, 16, 15, 15, 16, 15, 14, 15, 13, 18, 16, 15, 15, 15, 16, 15, 14, 16, 17, 16, 15, 18, 16, 15, 18, 16, 18, 17, 17, 15, 16, 18, 15, 16, 15, 16, 18, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 200 [16, 15, 18, 14, 16, 16, 14, 18, 14, 14, 16, 18, 14, 17, 15, 15, 14, 16, 14, 16, 16, 14, 15, 17, 16, 15, 16, 15, 16, 14, 15, 17, 16, 16, 17, 18, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 240 [17, 16, 16, 16, 16, 15, 15, 15, 16, 16, 17, 14, 15, 17, 17, 15, 15, 15, 16, 15, 16, 14, 14, 15, 14, 15, 16, 16, 15, 17, 15, 15, 17, 16, 16, 16, 17, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 280 [18, 15, 16, 15, 16, 14, 16, 15, 14, 17, 15, 15, 16, 18, 16, 15, 15, 15, 16, 17, 16, 15, 17, 15, 16, 15, 15, 16, 16, 18, 15, 16, 15, 16, 19, 16, 16, 16, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 320 [17, 15, 16, 16, 19, 14, 15, 15, 17, 16, 23, 15, 21, 15, 15, 16, 16, 18, 19, 16, 15, 18, 15, 14, 14, 14, 14, 15, 16, 16, 15, 15, 17, 16, 16, 16, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 360 [15, 15, 19, 16, 17, 17, 15, 17, 17, 16, 16, 16, 17, 15, 14, 16, 14, 15, 18, 16, 15, 14, 16, 18, 16, 17, 15, 15, 17, 15, 15, 16, 15, 15, 16, 15, 16, 15, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 400 [15, 16, 15, 15, 15, 15, 16, 17, 16, 15, 14, 17, 17, 18, 15, 16, 15, 16, 18, 16, 16, 16, 16, 16, 16, 17, 15, 15, 16, 16, 16, 17, 16, 18, 14, 15, 17, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 541 440 [17, 19, 16, 16, 14, 15, 16, 16, 17, 14, 16, 18, 17, 15, 14, 16, 16, 15, 15, 16, 15, 17, 17, 17, 15, 15, 14, 18, 14, 15, 15, 15, 16, 17, 15, 20, 16, 19, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 482
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 541 480 [18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 482 * 482 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 542
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 0 [15, 18, 16, 16, 17, 16, 16, 18, 18, 15, 15, 17, 20, 16, 16, 15, 16, 15, 17, 19, 20, 15, 17, 17, 18, 15, 16, 16, 16, 18, 16, 16, 15, 16, 15, 15, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 40 [15, 14, 15, 15, 15, 16, 17, 17, 16, 16, 14, 15, 16, 15, 16, 14, 16, 15, 16, 15, 15, 14, 16, 16, 18, 15, 19, 14, 17, 15, 18, 14, 15, 16, 17, 15, 16, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 80 [16, 15, 15, 15, 15, 16, 16, 16, 16, 14, 16, 16, 15, 14, 15, 17, 15, 16, 16, 15, 16, 14, 18, 15, 16, 16, 15, 18, 16, 14, 14, 16, 20, 16, 17, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 120 [17, 16, 13, 15, 16, 15, 15, 17, 15, 16, 16, 15, 16, 14, 16, 17, 14, 15, 16, 14, 15, 15, 19, 16, 18, 15, 16, 17, 16, 16, 14, 16, 17, 16, 17, 17, 15, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 160 [17, 16, 14, 17, 16, 15, 16, 17, 17, 15, 16, 17, 15, 15, 17, 17, 17, 16, 16, 15, 18, 17, 16, 13, 16, 17, 15, 14, 16, 19, 16, 15, 15, 17, 14, 14, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 200 [16, 15, 15, 16, 17, 15, 14, 16, 16, 18, 15, 15, 14, 18, 16, 14, 20, 17, 15, 15, 16, 16, 15, 18, 15, 19, 15, 15, 16, 14, 15, 18, 15, 17, 16, 17, 14, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 240 [15, 16, 16, 15, 14, 17, 16, 15, 14, 15, 16, 18, 19, 16, 16, 15, 18, 16, 15, 16, 16, 17, 15, 15, 19, 15, 16, 16, 15, 16, 15, 16, 15, 15, 16, 17, 14, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 280 [15, 15, 15, 16, 15, 16, 15, 15, 15, 16, 17, 16, 16, 17, 15, 17, 15, 14, 19, 16, 16, 15, 17, 16, 17, 15, 15, 15, 19, 14, 15, 16, 18, 16, 16, 17, 16, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 320 [17, 16, 16, 15, 15, 17, 14, 17, 17, 17, 15, 13, 15, 14, 17, 16, 16, 15, 16, 15, 15, 15, 17, 14, 17, 15, 19, 17, 16, 16, 16, 16, 16, 15, 18, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 360 [16, 17, 16, 16, 15, 15, 14, 15, 17, 15, 16, 15, 20, 16, 16, 14, 15, 16, 16, 16, 16, 17, 19, 18, 15, 17, 14, 16, 18, 15, 17, 15, 14, 20, 16, 15, 20, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 400 [17, 14, 16, 17, 15, 16, 17, 17, 14, 16, 15, 15, 16, 18, 15, 15, 15, 16, 20, 15, 17, 16, 16, 15, 15, 16, 17, 15, 15, 21, 15, 16, 15, 15, 16, 14, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 542 440 [17, 19, 18, 15, 16, 14, 15, 16, 16, 15, 14, 16, 15, 16, 14, 14, 18, 16, 17, 14, 16, 16, 16, 20, 17, 14, 16, 15, 16, 15, 15, 16, 15, 16, 18, 17, 15, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 481
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 542 480 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 481 * 481 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 543
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 543 0 [15, 15, 17, 15, 17, 17, 16, 16, 15, 15, 17, 15, 16, 14, 17, 16, 18, 16, 15, 16, 18, 14, 18, 17, 14, 18, 16, 18, 19, 15, 16, 17, 15, 19, 15, 17, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 543 40 [14, 17, 18, 18, 15, 16, 15, 16, 16, 13, 15, 17, 17, 16, 15, 17, 17, 15, 15, 16, 16, 19, 14, 15, 16, 16, 17, 16, 15, 15, 16, 16, 15, 13, 16, 15, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 543 80 [14, 16, 15, 17, 19, 16, 15, 17, 16, 16, 15, 15, 15, 15, 17, 15, 16, 19, 15, 15, 15, 17, 17, 15, 17, 14, 14, 16, 17, 19, 14, 15, 14, 15, 16, 17, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 543 120 [15, 15, 17, 15, 15, 16, 16, 18, 14, 15, 16, 16, 17, 15, 17, 15, 20, 17, 16, 15, 16, 16, 18, 14, 15, 16, 14, 16, 18, 15, 17, 14, 17, 17, 15, 16, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 543 160 [16, 14, 15, 18, 14, 16, 16, 16, 15, 17, 16, 15, 15, 16, 16, 17, 14, 16, 16, 16, 16, 16, 15, 16, 14, 15, 16, 16, 15, 16, 17, 16, 17, 16, 12, 15, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 543 200 [15, 16, 15, 15, 14, 15, 15, 16, 16, 17, 17, 17, 14, 17, 15, 16, 19, 18, 15, 15, 15, 16, 14, 15, 16, 17, 16, 15, 15, 14, 21, 16, 13, 15, 17, 16, 17, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 543 240 [18, 16, 16, 16, 16, 16, 16, 15, 15, 14, 14, 15, 16, 16, 17, 13, 19, 16, 15, 15, 16, 15, 16, 16, 16, 17, 16, 16, 15, 16, 18, 16, 18, 16, 15, 16, 18, 18, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 543 280 [17, 16, 17, 15, 15, 17, 16, 18, 14, 17, 14, 16, 16, 15, 14, 15, 15, 17, 14, 16, 16, 16, 14, 18, 15, 14, 15, 16, 15, 16, 15, 16, 15, 15, 16, 18, 15, 14, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 543 320 [15, 15, 19, 16, 17, 16, 14, 15, 15, 21, 17, 16, 17, 21, 18, 15, 17, 17, 15, 18, 19, 15, 15, 16, 15, 15, 16, 15, 18, 16, 17, 14, 16, 16, 15, 14, 14, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 543 360 [15, 15, 16, 17, 16, 14, 15, 16, 14, 16, 15, 15, 16, 16, 17, 16, 17, 17, 16, 16, 18, 18, 14, 13, 18, 16, 17, 14, 16, 17, 16, 16, 16, 17, 16, 16, 16, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 543 400 [17, 15, 18, 16, 16, 15, 15, 17, 15, 15, 16, 15, 17, 17, 16, 14, 14, 17, 16, 16, 16, 14, 15, 16, 16, 14, 17, 15, 15, 16, 16, 19, 15, 15, 16, 17, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 479
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 543 440 [15, 15, 14, 15, 16, 16, 15, 17, 14, 15, 16, 15, 15, 16, 16, 17, 14, 16, 15, 17, 20, 16, 16, 16, 15, 16, 15, 17, 15, 15, 18, 14, 16, 16, 17, 16, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 479 * 479 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 544
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 544 0 [14, 13, 15, 16, 17, 15, 15, 14, 16, 16, 14, 15, 15, 14, 18, 20, 15, 17, 16, 15, 14, 16, 15, 17, 19, 14, 15, 16, 15, 16, 16, 15, 19, 14, 16, 16, 15, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 544 40 [15, 15, 17, 14, 17, 15, 16, 16, 16, 16, 15, 13, 17, 15, 17, 15, 14, 16, 16, 15, 18, 14, 13, 15, 17, 17, 16, 15, 17, 18, 18, 14, 15, 17, 16, 16, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 544 80 [17, 16, 17, 14, 16, 15, 15, 15, 17, 21, 16, 17, 16, 16, 18, 16, 15, 17, 17, 16, 15, 15, 14, 19, 16, 16, 14, 18, 15, 14, 15, 16, 15, 17, 18, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 544 120 [15, 14, 14, 13, 16, 16, 17, 15, 14, 16, 17, 17, 14, 16, 15, 16, 16, 19, 14, 17, 16, 17, 16, 16, 14, 17, 17, 16, 17, 15, 15, 15, 16, 16, 15, 16, 19, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 544 160 [16, 14, 21, 16, 17, 16, 15, 15, 16, 15, 14, 15, 16, 17, 16, 16, 16, 14, 15, 16, 15, 16, 14, 14, 17, 15, 17, 14, 14, 16, 16, 16, 15, 14, 14, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 544 200 [16, 16, 17, 17, 14, 15, 15, 16, 15, 16, 16, 16, 15, 15, 16, 16, 16, 16, 16, 16, 17, 15, 15, 16, 18, 16, 15, 19, 14, 15, 16, 14, 16, 16, 15, 17, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 544 240 [16, 16, 15, 14, 14, 15, 14, 19, 20, 15, 15, 15, 19, 17, 14, 15, 18, 15, 15, 19, 15, 16, 16, 17, 16, 16, 15, 15, 16, 19, 15, 17, 14, 15, 16, 16, 16, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 544 280 [18, 17, 16, 15, 15, 15, 16, 17, 17, 15, 17, 16, 14, 14, 16, 16, 15, 16, 16, 16, 20, 18, 17, 14, 15, 17, 15, 16, 16, 15, 15, 16, 17, 16, 16, 17, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 544 320 [15, 15, 17, 15, 15, 15, 16, 15, 17, 16, 18, 16, 16, 19, 16, 15, 17, 16, 15, 19, 16, 17, 16, 16, 15, 16, 14, 15, 17, 19, 19, 17, 17, 16, 16, 15, 14, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 544 360 [16, 17, 15, 16, 16, 14, 15, 15, 17, 16, 16, 15, 17, 15, 16, 17, 17, 16, 15, 13, 16, 16, 15, 17, 16, 16, 17, 16, 15, 15, 21, 16, 15, 18, 15, 16, 17, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 544 400 [16, 15, 17, 17, 17, 16, 17, 16, 16, 16, 16, 16, 15, 17, 15, 16, 14, 14, 17, 15, 18, 16, 15, 15, 15, 14, 14, 15, 14, 17, 16, 17, 14, 18, 18, 16, 19, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 478
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 544 440 [16, 16, 17, 15, 16, 16, 17, 16, 19, 16, 17, 15, 15, 17, 16, 15, 15, 17, 17, 14, 15, 17, 16, 19, 20, 15, 20, 17, 15, 19, 16, 15, 15, 17, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 478 * 478 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 545
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 545 0 [19, 15, 16, 16, 16, 16, 15, 15, 17, 15, 13, 15, 15, 17, 16, 15, 16, 14, 15, 17, 17, 17, 14, 22, 16, 15, 15, 16, 14, 16, 16, 16, 17, 16, 15, 16, 14, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 545 40 [16, 19, 16, 15, 14, 17, 18, 18, 15, 14, 16, 18, 15, 16, 16, 17, 15, 17, 15, 15, 20, 15, 14, 18, 15, 15, 15, 15, 16, 16, 20, 18, 15, 19, 15, 15, 14, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 545 80 [16, 17, 16, 14, 17, 18, 16, 16, 17, 14, 15, 17, 17, 17, 17, 15, 17, 15, 17, 17, 18, 16, 16, 16, 14, 15, 14, 16, 16, 15, 15, 16, 15, 15, 17, 15, 15, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 545 120 [15, 16, 16, 14, 17, 16, 19, 18, 15, 17, 20, 19, 15, 17, 16, 16, 15, 17, 17, 14, 17, 15, 17, 15, 16, 16, 16, 14, 16, 15, 14, 16, 17, 16, 16, 16, 13, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 545 160 [17, 15, 15, 17, 16, 15, 15, 17, 17, 17, 18, 17, 16, 14, 15, 16, 15, 16, 16, 16, 15, 16, 14, 16, 17, 15, 15, 20, 16, 17, 17, 21, 15, 14, 16, 16, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 545 200 [14, 15, 18, 15, 16, 15, 16, 17, 15, 15, 15, 15, 15, 15, 17, 16, 15, 14, 17, 14, 14, 15, 15, 16, 14, 15, 16, 15, 15, 15, 14, 15, 16, 17, 18, 18, 17, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 545 240 [18, 16, 17, 16, 16, 16, 15, 16, 17, 14, 15, 16, 16, 16, 16, 16, 15, 16, 15, 17, 18, 15, 15, 17, 16, 20, 16, 16, 16, 14, 17, 14, 15, 16, 18, 15, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 545 280 [19, 14, 15, 16, 17, 15, 15, 15, 15, 18, 15, 16, 17, 19, 14, 15, 14, 16, 15, 16, 16, 17, 16, 18, 18, 15, 16, 16, 15, 17, 15, 16, 16, 16, 18, 14, 16, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 545 320 [16, 15, 18, 20, 19, 16, 15, 15, 16, 15, 17, 16, 15, 15, 19, 17, 18, 16, 14, 17, 19, 14, 16, 15, 15, 16, 15, 18, 17, 14, 15, 16, 21, 17, 15, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 545 360 [16, 15, 17, 16, 15, 14, 15, 16, 17, 16, 15, 16, 16, 18, 15, 15, 16, 16, 17, 15, 16, 15, 17, 15, 16, 15, 16, 16, 17, 15, 13, 14, 16, 16, 15, 20, 17, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 545 400 [17, 18, 14, 15, 19, 16, 18, 18, 17, 15, 16, 15, 16, 19, 16, 16, 17, 14, 17, 16, 14, 15, 16, 17, 15, 15, 16, 16, 19, 16, 15, 16, 15, 16, 17, 17, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 477
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 545 440 [15, 17, 16, 16, 15, 14, 16, 15, 16, 18, 17, 16, 17, 19, 14, 15, 14, 19, 17, 16, 14, 16, 15, 17, 14, 16, 16, 16, 15, 16, 15, 18, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 477 * 477 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
