import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL38 : List Nat := [574, 575, 576, 577, 578, 579, 580, 581, 582, 583]

set_option maxHeartbeats 0 in
theorem rowsOK38 : ∀ t ∈ rowsL38, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 574
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 574 0 [18, 17, 16, 15, 16, 18, 15, 17, 16, 15, 16, 16, 20, 15, 14, 17, 16, 15, 16, 15, 16, 15, 15, 13, 15, 15, 17, 15, 16, 14, 16, 14, 16, 17, 16, 14, 15, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 574 40 [16, 16, 16, 16, 14, 17, 15, 14, 17, 16, 16, 16, 18, 16, 16, 17, 17, 16, 15, 16, 15, 17, 18, 18, 16, 16, 17, 15, 16, 14, 17, 15, 15, 18, 16, 14, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 574 80 [15, 17, 15, 18, 15, 15, 15, 16, 18, 15, 16, 16, 15, 16, 16, 16, 18, 16, 15, 14, 15, 15, 15, 19, 18, 16, 15, 16, 15, 17, 16, 17, 18, 17, 16, 15, 16, 15, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 574 120 [19, 17, 16, 19, 15, 17, 14, 15, 17, 16, 17, 18, 16, 16, 14, 16, 17, 15, 16, 18, 17, 16, 15, 16, 16, 15, 17, 14, 15, 15, 16, 16, 16, 15, 15, 19, 17, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 574 160 [14, 16, 16, 15, 16, 14, 16, 18, 19, 17, 15, 16, 15, 17, 15, 19, 18, 16, 17, 15, 17, 15, 18, 15, 16, 16, 15, 15, 15, 15, 16, 16, 16, 15, 14, 15, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 574 200 [17, 15, 16, 14, 16, 15, 14, 14, 15, 15, 14, 18, 17, 15, 15, 13, 16, 16, 14, 19, 14, 14, 15, 17, 15, 16, 17, 16, 17, 17, 15, 16, 15, 13, 16, 16, 17, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 574 240 [13, 16, 16, 17, 18, 19, 15, 16, 16, 15, 17, 17, 16, 19, 16, 17, 14, 17, 15, 15, 18, 16, 16, 16, 15, 17, 15, 14, 17, 15, 15, 17, 17, 16, 17, 16, 15, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 574 280 [16, 15, 14, 14, 14, 16, 17, 15, 16, 16, 15, 14, 16, 14, 14, 17, 17, 15, 15, 15, 17, 17, 15, 19, 19, 20, 15, 15, 18, 15, 16, 21, 18, 16, 15, 15, 14, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 574 320 [15, 18, 16, 17, 14, 16, 15, 17, 14, 13, 14, 15, 15, 15, 15, 17, 16, 16, 15, 17, 16, 16, 14, 15, 15, 16, 14, 14, 16, 18, 15, 15, 14, 16, 16, 15, 14, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 574 360 [20, 15, 15, 15, 18, 16, 16, 16, 17, 15, 16, 15, 15, 15, 15, 17, 18, 14, 19, 16, 17, 15, 16, 16, 16, 16, 17, 15, 17, 15, 15, 15, 13, 16, 15, 17, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 574 400 [16, 16, 15, 18, 16, 16, 17, 14, 15, 16, 16, 16, 15, 16, 17, 15, 14, 15, 16, 15, 16, 15, 15, 15, 22, 16, 15, 16, 17, 17, 15, 14, 15, 17, 16, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 442
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 574 440 [16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 442 * 442 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 575
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 575 0 [16, 17, 14, 17, 15, 16, 20, 14, 14, 15, 16, 17, 18, 16, 15, 14, 15, 16, 15, 17, 15, 16, 16, 14, 16, 15, 16, 16, 15, 16, 18, 13, 17, 19, 16, 15, 16, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 575 40 [16, 16, 18, 15, 15, 15, 16, 16, 17, 16, 17, 16, 17, 14, 20, 16, 16, 15, 14, 19, 18, 15, 15, 19, 14, 16, 15, 19, 15, 16, 17, 17, 16, 19, 17, 15, 17, 14, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 575 80 [18, 15, 18, 17, 17, 15, 14, 14, 15, 16, 18, 15, 15, 15, 15, 16, 17, 14, 16, 14, 17, 19, 15, 17, 14, 15, 21, 14, 16, 14, 14, 16, 17, 16, 17, 17, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 575 120 [16, 15, 15, 18, 16, 14, 21, 15, 15, 15, 15, 17, 15, 16, 14, 15, 17, 16, 14, 15, 16, 16, 16, 19, 14, 16, 15, 15, 15, 16, 16, 17, 15, 14, 17, 16, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 575 160 [18, 18, 18, 19, 15, 14, 15, 16, 15, 14, 15, 16, 15, 16, 15, 17, 16, 18, 15, 17, 16, 16, 17, 17, 15, 15, 14, 16, 15, 15, 15, 15, 17, 15, 16, 15, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 575 200 [20, 24, 16, 18, 17, 16, 16, 16, 15, 14, 16, 19, 15, 16, 16, 15, 17, 16, 13, 14, 17, 15, 16, 16, 16, 15, 17, 15, 17, 16, 15, 17, 16, 21, 16, 19, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 575 240 [16, 15, 16, 15, 16, 16, 17, 16, 16, 15, 17, 15, 15, 16, 18, 15, 17, 17, 15, 14, 16, 18, 15, 15, 16, 20, 16, 15, 15, 14, 15, 18, 18, 16, 14, 16, 16, 18, 19, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 575 280 [15, 16, 15, 15, 18, 18, 15, 18, 16, 18, 16, 19, 15, 15, 16, 16, 19, 16, 15, 16, 14, 16, 15, 15, 16, 14, 16, 15, 15, 17, 15, 17, 14, 14, 17, 17, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 575 320 [15, 15, 15, 17, 16, 17, 19, 16, 16, 17, 14, 13, 16, 18, 15, 16, 15, 16, 16, 16, 14, 15, 18, 15, 17, 16, 14, 17, 15, 16, 18, 15, 17, 16, 15, 15, 18, 19, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 575 360 [16, 15, 17, 19, 16, 15, 16, 17, 17, 15, 16, 20, 17, 16, 15, 16, 16, 15, 15, 15, 16, 16, 17, 16, 18, 15, 17, 17, 16, 14, 14, 14, 14, 18, 18, 17, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 575 400 [16, 14, 16, 16, 13, 15, 15, 14, 17, 16, 16, 16, 14, 15, 18, 17, 17, 16, 16, 15, 14, 19, 17, 16, 15, 15, 18, 14, 18, 15, 14, 17, 15, 17, 15, 16, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 441
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 575 440 [17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 441 * 441 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 576
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 576 0 [17, 15, 15, 16, 15, 16, 15, 18, 15, 14, 16, 16, 17, 17, 16, 18, 16, 16, 16, 17, 16, 19, 18, 17, 18, 16, 16, 15, 16, 17, 17, 19, 18, 16, 16, 15, 16, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 576 40 [18, 15, 14, 18, 18, 15, 15, 15, 16, 14, 15, 16, 16, 16, 18, 16, 17, 14, 16, 16, 15, 15, 16, 14, 15, 15, 18, 18, 15, 13, 14, 16, 16, 18, 17, 15, 15, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 576 80 [16, 16, 17, 19, 16, 15, 15, 16, 15, 17, 15, 16, 20, 16, 15, 18, 15, 16, 14, 17, 16, 16, 16, 16, 13, 16, 14, 18, 15, 16, 15, 14, 15, 15, 15, 18, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 576 120 [15, 15, 16, 15, 14, 17, 15, 16, 16, 16, 16, 15, 15, 16, 16, 15, 17, 16, 17, 17, 16, 15, 16, 18, 18, 16, 15, 15, 17, 15, 17, 17, 15, 17, 18, 16, 15, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 576 160 [16, 16, 18, 16, 14, 16, 17, 16, 23, 15, 18, 20, 15, 16, 16, 15, 16, 15, 16, 14, 14, 16, 17, 17, 17, 15, 15, 15, 16, 15, 18, 15, 16, 16, 16, 14, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 576 200 [16, 14, 15, 15, 15, 18, 17, 17, 15, 15, 16, 17, 16, 17, 18, 18, 17, 15, 15, 16, 16, 17, 15, 16, 17, 14, 15, 17, 17, 16, 16, 15, 17, 15, 16, 14, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 576 240 [14, 14, 18, 15, 14, 17, 14, 16, 14, 16, 16, 14, 15, 15, 16, 15, 18, 14, 15, 17, 17, 18, 14, 16, 15, 17, 17, 17, 17, 15, 20, 14, 16, 15, 20, 18, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 576 280 [15, 15, 16, 17, 17, 17, 15, 16, 18, 15, 15, 15, 16, 16, 16, 16, 16, 14, 19, 16, 16, 15, 15, 15, 14, 17, 14, 14, 15, 14, 19, 16, 16, 16, 14, 16, 19, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 576 320 [16, 15, 16, 16, 14, 15, 16, 16, 18, 15, 18, 15, 16, 15, 16, 16, 17, 16, 18, 16, 17, 18, 16, 16, 16, 20, 15, 17, 14, 17, 14, 15, 15, 15, 15, 17, 16, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 576 360 [17, 17, 16, 18, 15, 17, 15, 15, 15, 16, 16, 16, 14, 16, 17, 15, 15, 16, 17, 16, 14, 16, 17, 18, 15, 15, 16, 19, 17, 16, 15, 15, 16, 15, 15, 16, 18, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 439
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 576 400 [22, 17, 16, 14, 19, 17, 17, 17, 16, 15, 15, 15, 17, 15, 14, 15, 18, 16, 13, 14, 16, 16, 17, 13, 15, 16, 15, 14, 15, 16, 15, 17, 18, 15, 14, 14, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 439 * 439 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 577
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 577 0 [17, 15, 14, 17, 14, 17, 16, 14, 21, 16, 15, 16, 17, 17, 15, 15, 15, 17, 16, 15, 16, 15, 15, 14, 18, 15, 16, 17, 16, 14, 15, 15, 14, 17, 15, 19, 19, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 577 40 [14, 15, 17, 17, 15, 19, 15, 14, 14, 16, 15, 17, 16, 15, 15, 15, 18, 16, 15, 15, 17, 16, 17, 17, 15, 17, 15, 16, 14, 15, 16, 15, 16, 15, 15, 15, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 577 80 [17, 16, 17, 17, 15, 15, 15, 15, 16, 18, 16, 15, 15, 18, 16, 16, 17, 16, 17, 14, 15, 16, 15, 15, 18, 16, 15, 17, 15, 15, 17, 15, 15, 15, 15, 15, 15, 16, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 577 120 [14, 14, 16, 16, 13, 15, 15, 16, 16, 14, 18, 16, 16, 15, 16, 14, 16, 15, 18, 17, 15, 14, 15, 16, 15, 16, 16, 19, 18, 16, 16, 15, 15, 17, 16, 16, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 577 160 [15, 17, 16, 15, 15, 15, 17, 16, 16, 19, 15, 18, 15, 15, 17, 16, 15, 16, 14, 15, 14, 16, 15, 17, 16, 17, 15, 14, 17, 18, 14, 15, 16, 15, 15, 16, 15, 16, 20, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 577 200 [16, 19, 15, 15, 16, 17, 15, 17, 18, 19, 19, 15, 17, 14, 15, 15, 17, 15, 16, 15, 15, 14, 16, 15, 18, 15, 16, 15, 16, 17, 14, 17, 19, 15, 16, 16, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 577 240 [15, 16, 15, 15, 19, 15, 14, 15, 14, 16, 17, 16, 14, 14, 14, 15, 16, 14, 15, 18, 14, 14, 16, 15, 17, 17, 16, 15, 17, 17, 18, 17, 16, 16, 15, 15, 15, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 577 280 [17, 15, 15, 15, 16, 18, 15, 19, 16, 16, 15, 17, 15, 15, 16, 17, 15, 18, 19, 17, 15, 16, 17, 14, 15, 17, 14, 14, 15, 14, 19, 19, 16, 16, 15, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 577 320 [16, 15, 16, 16, 15, 15, 15, 17, 15, 15, 15, 18, 17, 17, 18, 19, 15, 16, 16, 17, 17, 16, 17, 15, 18, 16, 17, 16, 19, 15, 17, 16, 16, 14, 17, 17, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 577 360 [19, 16, 14, 18, 15, 15, 16, 15, 18, 18, 16, 16, 15, 15, 16, 18, 18, 14, 16, 16, 17, 15, 15, 16, 17, 16, 16, 18, 17, 15, 15, 15, 16, 16, 17, 15, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 438
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 577 400 [16, 17, 15, 15, 17, 17, 16, 15, 15, 15, 15, 15, 15, 16, 17, 16, 15, 15, 16, 18, 14, 17, 19, 15, 16, 15, 17, 17, 16, 14, 16, 15, 15, 18, 14, 15, 21, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 438 * 438 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 578
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 578 0 [21, 17, 15, 20, 15, 16, 14, 16, 16, 15, 15, 18, 15, 15, 16, 15, 19, 16, 15, 14, 16, 17, 17, 16, 16, 16, 15, 17, 15, 16, 15, 16, 16, 16, 15, 17, 18, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 578 40 [15, 14, 20, 15, 15, 19, 17, 18, 14, 15, 16, 14, 15, 15, 15, 15, 17, 17, 17, 14, 18, 16, 16, 16, 16, 14, 15, 17, 15, 16, 17, 15, 15, 14, 13, 17, 16, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 578 80 [16, 15, 14, 16, 15, 15, 15, 15, 15, 14, 17, 14, 15, 15, 18, 16, 16, 15, 15, 15, 16, 13, 17, 18, 17, 16, 16, 14, 16, 17, 16, 19, 16, 15, 15, 15, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 578 120 [15, 17, 16, 16, 15, 14, 16, 16, 17, 15, 14, 18, 14, 19, 15, 15, 15, 16, 16, 16, 16, 19, 15, 15, 15, 18, 15, 17, 17, 16, 16, 16, 14, 17, 16, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 578 160 [16, 15, 15, 15, 17, 16, 16, 18, 17, 16, 14, 17, 16, 15, 17, 18, 15, 15, 16, 15, 14, 13, 16, 16, 15, 14, 15, 16, 16, 14, 14, 18, 15, 15, 17, 16, 16, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 578 200 [17, 16, 17, 16, 15, 17, 16, 15, 16, 16, 16, 16, 17, 18, 15, 16, 15, 15, 16, 15, 20, 15, 17, 14, 15, 15, 17, 18, 16, 15, 16, 15, 14, 18, 16, 15, 18, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 578 240 [14, 15, 14, 16, 16, 17, 14, 14, 16, 16, 15, 15, 17, 15, 14, 17, 17, 16, 17, 15, 16, 15, 14, 16, 15, 15, 17, 17, 18, 17, 17, 15, 15, 16, 15, 13, 17, 17, 21, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 578 280 [17, 15, 15, 17, 16, 16, 15, 16, 16, 16, 15, 16, 16, 14, 16, 15, 18, 15, 17, 16, 15, 16, 18, 15, 17, 16, 16, 15, 15, 15, 16, 17, 14, 15, 15, 18, 19, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 578 320 [15, 17, 16, 15, 15, 15, 17, 15, 15, 14, 15, 15, 16, 17, 16, 14, 14, 15, 15, 16, 16, 17, 17, 16, 16, 16, 19, 15, 18, 16, 16, 14, 15, 15, 17, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 578 360 [15, 16, 17, 14, 16, 18, 17, 16, 16, 17, 17, 18, 15, 16, 16, 15, 15, 16, 16, 15, 16, 15, 18, 17, 16, 17, 20, 15, 16, 16, 17, 15, 15, 18, 16, 17, 15, 14, 17, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 437
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 578 400 [17, 15, 17, 16, 15, 16, 14, 14, 14, 19, 15, 17, 16, 15, 15, 19, 19, 14, 16, 17, 17, 15, 16, 17, 15, 19, 20, 16, 16, 13, 15, 19, 14, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 437 * 437 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 579
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 579 0 [19, 15, 18, 16, 17, 15, 15, 18, 15, 14, 15, 17, 18, 16, 16, 17, 15, 16, 16, 16, 16, 16, 15, 15, 14, 16, 15, 16, 15, 14, 19, 16, 13, 16, 15, 18, 18, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 579 40 [18, 15, 15, 14, 16, 16, 16, 16, 16, 16, 18, 18, 17, 18, 16, 15, 16, 17, 17, 17, 16, 17, 15, 16, 15, 19, 14, 16, 17, 15, 15, 17, 15, 18, 18, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 579 80 [20, 14, 21, 17, 15, 15, 14, 17, 17, 15, 15, 16, 18, 16, 15, 16, 14, 15, 16, 16, 16, 17, 15, 15, 15, 16, 20, 15, 17, 19, 16, 16, 16, 14, 15, 17, 16, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 579 120 [18, 16, 17, 15, 15, 15, 17, 15, 16, 16, 15, 15, 16, 16, 15, 16, 19, 21, 15, 17, 14, 15, 15, 15, 15, 18, 17, 15, 16, 15, 16, 16, 16, 15, 16, 15, 19, 16, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 579 160 [17, 16, 15, 15, 15, 15, 16, 18, 16, 14, 19, 15, 18, 17, 15, 15, 15, 15, 17, 15, 17, 17, 15, 19, 15, 16, 17, 16, 19, 15, 19, 15, 17, 15, 18, 17, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 579 200 [14, 16, 14, 14, 16, 16, 15, 14, 14, 14, 17, 15, 15, 15, 15, 15, 15, 20, 16, 16, 15, 16, 15, 16, 15, 14, 15, 14, 17, 16, 15, 15, 16, 16, 16, 15, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 579 240 [17, 17, 15, 15, 17, 16, 15, 15, 16, 16, 15, 15, 15, 16, 15, 17, 18, 15, 18, 17, 15, 16, 15, 14, 14, 18, 15, 17, 14, 15, 16, 17, 16, 16, 14, 14, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 579 280 [16, 17, 15, 17, 16, 15, 16, 19, 17, 16, 16, 15, 14, 15, 17, 16, 14, 15, 16, 15, 16, 17, 15, 16, 14, 17, 15, 15, 16, 15, 16, 16, 16, 16, 15, 17, 17, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 579 320 [19, 16, 15, 15, 16, 14, 16, 16, 16, 14, 15, 18, 16, 16, 14, 14, 17, 15, 15, 16, 14, 16, 15, 18, 17, 16, 14, 14, 17, 15, 15, 16, 16, 15, 18, 17, 15, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 579 360 [16, 17, 17, 15, 16, 16, 17, 18, 15, 18, 15, 17, 17, 17, 16, 14, 15, 16, 15, 15, 15, 15, 16, 18, 15, 15, 16, 16, 15, 17, 17, 17, 15, 15, 16, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 435
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 579 400 [15, 14, 16, 15, 16, 16, 16, 14, 15, 15, 16, 15, 16, 15, 14, 20, 18, 17, 15, 18, 15, 17, 16, 17, 17, 15, 17, 16, 16, 15, 14, 18, 15, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 435 * 435 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 580
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 580 0 [17, 16, 15, 18, 17, 16, 15, 17, 17, 15, 15, 17, 16, 15, 14, 16, 15, 14, 15, 15, 15, 15, 17, 19, 16, 17, 17, 17, 16, 13, 15, 14, 14, 14, 16, 14, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 580 40 [16, 14, 16, 14, 16, 16, 15, 16, 15, 17, 17, 19, 15, 17, 17, 16, 19, 15, 16, 15, 15, 17, 14, 16, 18, 18, 18, 16, 16, 15, 14, 16, 18, 16, 18, 15, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 580 80 [15, 17, 15, 22, 16, 16, 15, 16, 16, 18, 14, 15, 16, 15, 16, 18, 16, 14, 16, 15, 16, 14, 19, 14, 15, 21, 15, 15, 16, 17, 17, 19, 14, 17, 16, 16, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 580 120 [14, 16, 17, 16, 19, 17, 19, 16, 16, 15, 17, 14, 16, 15, 16, 15, 14, 16, 16, 16, 17, 18, 15, 14, 15, 16, 15, 17, 15, 18, 17, 15, 15, 16, 15, 16, 17, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 580 160 [16, 20, 16, 14, 15, 15, 18, 17, 15, 15, 16, 15, 16, 15, 17, 16, 16, 15, 17, 16, 17, 15, 15, 17, 18, 17, 15, 18, 15, 17, 15, 16, 14, 16, 16, 19, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 580 200 [14, 15, 14, 14, 14, 16, 17, 17, 16, 15, 16, 16, 16, 14, 15, 15, 15, 16, 16, 16, 15, 18, 15, 14, 15, 17, 16, 17, 18, 16, 15, 16, 17, 16, 15, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 580 240 [15, 17, 15, 18, 16, 15, 18, 14, 16, 15, 16, 17, 17, 15, 16, 16, 16, 16, 15, 15, 17, 15, 16, 15, 13, 16, 18, 17, 17, 21, 16, 15, 16, 17, 15, 14, 17, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 580 280 [16, 20, 15, 16, 17, 15, 15, 15, 14, 15, 16, 16, 17, 21, 18, 17, 15, 17, 18, 15, 18, 17, 17, 15, 15, 16, 14, 18, 16, 20, 15, 15, 16, 15, 15, 16, 17, 16, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 580 320 [14, 18, 14, 16, 15, 14, 16, 16, 15, 16, 15, 17, 17, 16, 15, 15, 15, 17, 17, 16, 16, 16, 16, 16, 15, 18, 14, 15, 15, 15, 19, 15, 15, 16, 16, 16, 17, 21, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 580 360 [17, 15, 17, 17, 15, 15, 16, 15, 15, 16, 17, 16, 18, 18, 14, 14, 16, 17, 16, 16, 15, 17, 19, 14, 14, 14, 16, 16, 17, 16, 14, 16, 14, 17, 16, 15, 13, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 434
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 580 400 [16, 15, 17, 17, 16, 16, 14, 14, 16, 16, 15, 16, 15, 15, 15, 17, 16, 16, 14, 15, 17, 16, 16, 16, 17, 15, 15, 20, 14, 16, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 434 * 434 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 581
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 581 0 [17, 15, 16, 16, 16, 16, 17, 15, 15, 16, 17, 16, 14, 17, 16, 15, 17, 15, 18, 15, 14, 16, 19, 16, 15, 15, 17, 15, 16, 16, 14, 14, 16, 16, 17, 15, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 581 40 [15, 17, 15, 17, 16, 17, 17, 18, 17, 16, 15, 15, 15, 15, 15, 15, 18, 16, 16, 14, 16, 18, 16, 15, 17, 15, 17, 17, 16, 15, 16, 15, 15, 17, 16, 16, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 581 80 [15, 14, 16, 19, 17, 16, 15, 16, 15, 15, 15, 14, 16, 16, 19, 15, 15, 16, 16, 18, 16, 15, 16, 18, 15, 16, 15, 16, 17, 15, 15, 15, 14, 16, 15, 16, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 581 120 [16, 17, 15, 15, 14, 16, 16, 16, 14, 15, 15, 17, 16, 15, 15, 16, 17, 17, 16, 16, 15, 17, 14, 16, 16, 15, 16, 16, 16, 15, 15, 18, 17, 16, 16, 16, 15, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 581 160 [15, 16, 15, 18, 15, 17, 17, 15, 16, 15, 16, 17, 17, 14, 15, 16, 15, 15, 15, 15, 15, 14, 16, 17, 17, 15, 16, 18, 20, 14, 15, 15, 15, 16, 16, 14, 14, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 581 200 [15, 16, 16, 14, 15, 17, 15, 17, 15, 17, 16, 16, 16, 15, 14, 17, 15, 17, 16, 16, 16, 15, 16, 15, 20, 16, 16, 17, 17, 15, 16, 14, 15, 17, 16, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 581 240 [16, 17, 15, 16, 18, 15, 17, 14, 15, 17, 14, 16, 15, 18, 15, 19, 16, 14, 15, 18, 17, 16, 15, 17, 16, 15, 15, 17, 15, 14, 17, 14, 14, 17, 17, 15, 17, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 581 280 [15, 17, 15, 16, 14, 16, 15, 16, 20, 18, 17, 18, 16, 15, 17, 16, 15, 17, 19, 14, 17, 15, 15, 19, 18, 16, 16, 15, 17, 16, 14, 15, 16, 17, 17, 16, 20, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 581 320 [15, 16, 18, 17, 16, 17, 15, 15, 17, 15, 14, 17, 19, 16, 14, 14, 15, 17, 16, 16, 18, 14, 16, 16, 18, 15, 15, 15, 15, 16, 16, 17, 16, 15, 16, 16, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 581 360 [15, 18, 16, 15, 18, 18, 17, 16, 13, 14, 16, 17, 18, 16, 16, 16, 18, 15, 15, 17, 16, 17, 17, 17, 17, 16, 14, 14, 16, 16, 17, 14, 16, 15, 15, 17, 14, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 433
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 581 400 [15, 15, 16, 15, 18, 22, 15, 16, 15, 17, 16, 19, 17, 17, 14, 15, 15, 15, 16, 16, 16, 17, 16, 15, 15, 17, 17, 16, 19, 14, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 433 * 433 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 582
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 582 0 [17, 15, 15, 15, 17, 15, 19, 18, 15, 15, 14, 18, 16, 17, 15, 15, 15, 14, 18, 16, 15, 16, 16, 15, 16, 20, 15, 21, 17, 17, 16, 16, 17, 18, 18, 16, 16, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 582 40 [16, 15, 16, 18, 15, 15, 17, 16, 13, 16, 17, 14, 15, 16, 15, 18, 15, 14, 16, 17, 14, 17, 16, 14, 14, 15, 16, 15, 19, 15, 14, 15, 15, 16, 15, 14, 20, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 582 80 [14, 18, 15, 17, 17, 16, 15, 17, 15, 17, 15, 15, 17, 15, 18, 15, 15, 16, 18, 14, 15, 14, 16, 19, 16, 22, 16, 16, 17, 16, 16, 17, 16, 14, 16, 15, 16, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 582 120 [16, 17, 18, 17, 15, 16, 15, 16, 16, 17, 17, 16, 16, 15, 16, 15, 15, 17, 15, 18, 16, 15, 15, 16, 15, 15, 17, 15, 15, 17, 16, 16, 17, 16, 17, 18, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 582 160 [15, 16, 14, 15, 13, 15, 17, 16, 16, 15, 17, 16, 15, 15, 16, 17, 15, 15, 16, 14, 17, 15, 15, 17, 15, 15, 17, 16, 14, 17, 15, 14, 15, 14, 17, 15, 17, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 582 200 [16, 16, 14, 17, 17, 15, 17, 15, 16, 16, 15, 17, 17, 18, 15, 18, 17, 15, 17, 15, 16, 15, 15, 17, 15, 15, 16, 16, 17, 18, 16, 15, 16, 17, 15, 14, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 582 240 [15, 15, 14, 14, 16, 15, 15, 21, 14, 15, 17, 14, 15, 15, 16, 17, 16, 16, 14, 17, 19, 15, 18, 17, 17, 16, 16, 15, 16, 14, 15, 16, 16, 16, 16, 16, 14, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 582 280 [17, 17, 14, 19, 15, 17, 16, 17, 16, 16, 15, 17, 16, 16, 17, 15, 14, 15, 17, 16, 15, 13, 14, 15, 17, 17, 15, 14, 15, 14, 19, 15, 21, 13, 16, 15, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 582 320 [15, 18, 15, 18, 15, 15, 16, 16, 15, 15, 15, 15, 16, 16, 15, 17, 16, 16, 18, 15, 17, 16, 15, 14, 15, 16, 17, 16, 16, 16, 18, 16, 14, 16, 16, 15, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 582 360 [18, 16, 17, 18, 20, 18, 16, 15, 19, 16, 17, 17, 17, 15, 14, 16, 15, 15, 15, 14, 13, 19, 16, 15, 16, 13, 15, 17, 15, 17, 18, 17, 17, 17, 19, 17, 16, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 431
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 582 400 [15, 16, 17, 17, 15, 15, 15, 16, 16, 18, 16, 16, 16, 14, 15, 17, 15, 17, 15, 15, 15, 16, 17, 15, 14, 15, 17, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 431 * 431 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 583
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 583 0 [19, 17, 15, 15, 14, 18, 15, 15, 14, 15, 17, 16, 18, 17, 15, 15, 16, 15, 14, 17, 15, 17, 17, 17, 15, 16, 15, 16, 16, 18, 18, 17, 15, 17, 17, 16, 19, 15, 23, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 583 40 [14, 16, 16, 15, 16, 15, 15, 16, 18, 15, 16, 15, 17, 15, 16, 15, 16, 15, 15, 14, 16, 14, 14, 19, 16, 17, 17, 16, 16, 15, 17, 21, 16, 14, 17, 15, 15, 14, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 583 80 [17, 15, 15, 17, 18, 14, 15, 15, 16, 15, 16, 16, 15, 15, 18, 14, 18, 15, 17, 17, 20, 16, 16, 17, 15, 16, 16, 15, 16, 15, 16, 15, 16, 17, 14, 15, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 583 120 [16, 18, 18, 15, 16, 14, 16, 17, 16, 16, 15, 15, 16, 15, 17, 16, 16, 18, 16, 15, 16, 14, 16, 15, 15, 17, 15, 18, 19, 16, 16, 16, 17, 17, 14, 15, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 583 160 [18, 15, 16, 16, 15, 16, 16, 15, 16, 16, 14, 14, 18, 16, 16, 17, 18, 18, 16, 15, 15, 14, 16, 17, 17, 16, 15, 15, 16, 16, 15, 15, 15, 14, 16, 15, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 583 200 [17, 16, 14, 15, 18, 18, 16, 18, 15, 15, 16, 16, 17, 17, 15, 16, 16, 15, 15, 17, 16, 19, 17, 15, 17, 16, 16, 17, 17, 16, 15, 14, 15, 15, 15, 17, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 583 240 [14, 14, 14, 15, 16, 14, 15, 14, 16, 19, 14, 15, 15, 17, 15, 15, 16, 15, 15, 15, 15, 18, 14, 15, 14, 18, 16, 18, 15, 15, 18, 15, 19, 16, 16, 17, 15, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 583 280 [15, 16, 17, 16, 16, 17, 14, 16, 16, 14, 15, 15, 16, 15, 14, 15, 15, 15, 15, 14, 16, 17, 14, 16, 15, 16, 15, 15, 16, 15, 18, 15, 15, 14, 15, 16, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 583 320 [15, 18, 17, 14, 18, 16, 15, 17, 18, 19, 14, 17, 15, 17, 16, 17, 15, 16, 16, 18, 15, 15, 15, 18, 16, 18, 18, 14, 16, 17, 13, 16, 16, 17, 17, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 583 360 [17, 15, 15, 16, 16, 17, 15, 17, 15, 14, 17, 16, 20, 17, 16, 16, 16, 15, 15, 15, 16, 14, 14, 16, 14, 15, 16, 16, 16, 17, 15, 16, 16, 15, 15, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 430
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 583 400 [16, 15, 15, 13, 15, 16, 16, 16, 16, 15, 16, 15, 15, 14, 18, 16, 17, 23, 15, 15, 15, 17, 16, 16, 16, 15, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 430 * 430 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
