import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL33 : List Nat := [528, 529, 530, 531, 532, 533, 534, 535, 536]

set_option maxHeartbeats 0 in
theorem rowsOK33 : ∀ t ∈ rowsL33, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 528
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 0 [17, 16, 16, 14, 17, 15, 16, 19, 16, 14, 17, 15, 15, 16, 15, 15, 19, 17, 18, 16, 16, 14, 15, 18, 14, 17, 16, 16, 16, 15, 16, 17, 14, 17, 16, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 40 [15, 15, 18, 15, 17, 17, 17, 14, 15, 16, 16, 20, 17, 15, 16, 15, 15, 16, 16, 17, 16, 17, 16, 15, 15, 18, 15, 16, 15, 15, 15, 16, 18, 17, 15, 17, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 80 [15, 15, 16, 15, 16, 15, 15, 16, 17, 17, 15, 14, 18, 15, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 16, 20, 15, 15, 15, 16, 16, 16, 17, 14, 15, 16, 21, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 120 [16, 17, 15, 15, 15, 14, 17, 15, 15, 17, 15, 16, 17, 15, 15, 17, 14, 16, 17, 17, 15, 17, 14, 15, 16, 15, 16, 14, 15, 18, 18, 16, 16, 15, 16, 15, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 160 [19, 17, 14, 15, 17, 18, 17, 16, 17, 20, 15, 15, 16, 17, 16, 16, 15, 15, 20, 16, 14, 15, 15, 16, 15, 17, 15, 14, 17, 15, 15, 16, 14, 17, 16, 16, 15, 17, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 200 [16, 15, 16, 15, 15, 17, 18, 18, 18, 20, 17, 17, 15, 15, 15, 20, 17, 17, 15, 15, 15, 15, 16, 15, 15, 15, 17, 17, 15, 15, 13, 15, 17, 15, 17, 16, 14, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 240 [16, 15, 16, 18, 17, 16, 18, 15, 15, 16, 14, 15, 15, 16, 15, 15, 15, 17, 16, 16, 16, 15, 17, 22, 17, 16, 15, 17, 15, 16, 17, 15, 14, 15, 19, 15, 14, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 280 [16, 17, 14, 17, 15, 15, 17, 18, 16, 17, 18, 15, 17, 15, 16, 16, 16, 15, 15, 15, 15, 15, 17, 17, 16, 16, 17, 15, 14, 14, 15, 17, 19, 16, 15, 16, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 320 [16, 16, 15, 16, 16, 17, 16, 15, 16, 15, 15, 14, 14, 17, 13, 15, 15, 15, 19, 17, 16, 17, 15, 16, 19, 16, 14, 15, 15, 15, 16, 16, 15, 18, 15, 15, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 360 [14, 17, 18, 16, 15, 19, 18, 16, 15, 15, 17, 14, 15, 15, 16, 16, 17, 16, 17, 16, 16, 18, 16, 15, 17, 15, 17, 15, 16, 17, 15, 15, 16, 16, 14, 14, 17, 15, 18, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 400 [17, 17, 15, 15, 15, 15, 16, 16, 15, 16, 17, 16, 16, 16, 15, 17, 16, 16, 15, 17, 14, 13, 15, 17, 14, 17, 16, 16, 16, 16, 15, 15, 16, 14, 18, 16, 15, 18, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 528 440 [16, 15, 18, 15, 17, 15, 16, 18, 18, 16, 17, 15, 17, 15, 17, 17, 14, 17, 16, 15, 15, 17, 19, 16, 16, 16, 15, 16, 16, 15, 15, 16, 16, 15, 14, 19, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 496
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 528 480 [16, 13, 15, 17, 16, 14, 16, 15, 17, 15, 15, 14, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 496 * 496 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 529
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 0 [16, 16, 15, 16, 15, 16, 17, 15, 14, 15, 14, 15, 16, 14, 17, 15, 16, 14, 15, 17, 15, 16, 16, 16, 16, 16, 16, 16, 17, 16, 15, 14, 14, 16, 15, 16, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 40 [15, 17, 17, 14, 14, 14, 15, 21, 15, 18, 14, 15, 20, 15, 16, 18, 15, 14, 14, 14, 16, 14, 16, 14, 15, 16, 16, 15, 16, 15, 17, 16, 14, 15, 14, 15, 18, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 80 [16, 15, 15, 15, 16, 16, 17, 17, 16, 15, 16, 14, 17, 16, 15, 16, 15, 17, 16, 15, 17, 19, 16, 15, 16, 13, 17, 16, 17, 14, 15, 17, 15, 16, 15, 15, 18, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 120 [18, 19, 14, 17, 15, 18, 16, 16, 17, 16, 14, 17, 17, 15, 15, 14, 17, 18, 16, 15, 15, 15, 17, 17, 17, 19, 15, 17, 15, 15, 14, 15, 14, 14, 16, 16, 15, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 160 [15, 15, 15, 14, 15, 15, 15, 15, 17, 15, 14, 18, 17, 15, 15, 14, 17, 17, 15, 17, 14, 15, 16, 16, 15, 15, 16, 18, 15, 18, 18, 16, 16, 20, 15, 15, 14, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 200 [15, 14, 15, 15, 15, 15, 15, 18, 16, 15, 16, 19, 17, 14, 14, 16, 16, 16, 19, 16, 15, 16, 16, 15, 15, 15, 14, 17, 16, 15, 18, 14, 15, 15, 15, 17, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 240 [15, 15, 16, 17, 15, 18, 16, 16, 17, 14, 15, 17, 15, 17, 17, 15, 15, 15, 17, 19, 16, 15, 17, 16, 15, 14, 16, 16, 16, 15, 14, 16, 18, 14, 15, 14, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 280 [15, 16, 17, 15, 18, 14, 16, 17, 14, 15, 16, 15, 16, 19, 16, 15, 18, 15, 18, 15, 17, 17, 16, 15, 16, 20, 18, 18, 17, 14, 15, 17, 16, 14, 15, 17, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 320 [17, 15, 14, 14, 16, 16, 16, 18, 16, 15, 15, 18, 16, 16, 15, 15, 14, 15, 17, 16, 15, 16, 17, 16, 16, 15, 16, 15, 14, 15, 18, 16, 18, 18, 17, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 360 [16, 15, 17, 16, 16, 20, 18, 16, 15, 16, 15, 15, 17, 15, 15, 15, 16, 16, 16, 15, 16, 16, 16, 15, 15, 15, 14, 15, 16, 16, 16, 16, 15, 17, 16, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 400 [17, 15, 15, 18, 15, 15, 15, 15, 15, 15, 14, 16, 17, 16, 15, 14, 15, 14, 16, 14, 16, 18, 15, 15, 14, 14, 18, 14, 17, 15, 15, 15, 15, 17, 16, 14, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 529 440 [15, 16, 15, 16, 14, 15, 15, 15, 15, 15, 16, 16, 17, 15, 15, 17, 15, 15, 15, 17, 16, 16, 17, 16, 15, 15, 15, 14, 16, 15, 15, 17, 15, 17, 16, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 495
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 529 480 [16, 16, 16, 14, 14, 16, 16, 16, 16, 15, 14, 14, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 495 * 495 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 530
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 0 [16, 15, 16, 17, 16, 17, 16, 15, 15, 15, 16, 15, 15, 16, 16, 16, 15, 16, 16, 14, 15, 16, 16, 16, 15, 16, 20, 15, 15, 16, 17, 15, 15, 15, 15, 15, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 40 [14, 15, 15, 15, 16, 15, 14, 16, 16, 17, 16, 18, 14, 15, 15, 17, 16, 16, 15, 16, 16, 15, 15, 15, 22, 16, 16, 16, 15, 17, 17, 15, 15, 18, 15, 16, 16, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 80 [13, 16, 15, 18, 14, 14, 16, 15, 16, 14, 15, 15, 15, 16, 14, 16, 17, 16, 15, 16, 16, 16, 15, 14, 15, 15, 15, 15, 15, 15, 19, 15, 15, 14, 16, 16, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 120 [18, 15, 15, 16, 18, 17, 17, 17, 16, 15, 19, 15, 14, 15, 20, 17, 15, 15, 15, 16, 15, 13, 16, 18, 15, 18, 18, 15, 16, 15, 15, 18, 14, 16, 14, 16, 14, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 160 [14, 15, 17, 15, 16, 16, 17, 16, 14, 17, 19, 16, 15, 15, 15, 17, 15, 15, 15, 16, 16, 16, 15, 14, 15, 15, 16, 17, 17, 16, 17, 15, 21, 17, 19, 16, 17, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 200 [16, 14, 14, 15, 15, 15, 15, 15, 14, 15, 14, 14, 15, 14, 14, 14, 15, 16, 16, 17, 16, 15, 16, 15, 15, 13, 15, 16, 16, 16, 16, 16, 16, 15, 17, 14, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 240 [16, 16, 17, 17, 15, 15, 15, 18, 17, 18, 16, 17, 17, 15, 18, 17, 15, 22, 17, 15, 15, 18, 16, 14, 18, 16, 14, 16, 16, 15, 15, 15, 15, 16, 15, 16, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 280 [15, 16, 17, 17, 15, 15, 14, 15, 16, 16, 14, 15, 16, 16, 17, 15, 15, 15, 21, 15, 16, 16, 15, 15, 16, 14, 15, 16, 16, 15, 17, 18, 17, 16, 15, 17, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 320 [16, 15, 16, 17, 16, 16, 17, 15, 19, 15, 15, 17, 15, 15, 19, 17, 15, 15, 16, 16, 17, 15, 15, 18, 17, 17, 15, 15, 14, 17, 16, 15, 15, 18, 16, 16, 17, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 360 [17, 16, 19, 16, 16, 16, 14, 15, 16, 18, 16, 16, 15, 16, 16, 16, 18, 16, 18, 16, 15, 14, 16, 15, 16, 14, 16, 15, 15, 17, 17, 14, 16, 15, 15, 15, 14, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 400 [16, 16, 15, 14, 17, 18, 15, 16, 15, 15, 17, 14, 15, 18, 18, 16, 18, 18, 18, 14, 14, 16, 17, 15, 15, 15, 18, 15, 19, 16, 17, 16, 18, 17, 17, 18, 14, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 530 440 [15, 16, 14, 14, 18, 14, 14, 16, 17, 16, 16, 14, 15, 17, 19, 14, 15, 16, 14, 16, 16, 14, 16, 16, 17, 16, 16, 15, 15, 13, 16, 17, 16, 15, 14, 15, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 494
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 530 480 [17, 19, 17, 16, 16, 16, 16, 14, 14, 15, 16, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 494 * 494 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 531
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 0 [16, 15, 15, 16, 19, 18, 20, 15, 14, 14, 15, 14, 15, 17, 20, 17, 15, 16, 18, 15, 16, 15, 16, 19, 18, 17, 15, 16, 15, 17, 15, 14, 15, 18, 14, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 40 [15, 16, 15, 15, 16, 16, 16, 15, 17, 15, 16, 15, 15, 15, 16, 16, 14, 14, 14, 15, 15, 18, 16, 16, 17, 16, 15, 15, 15, 15, 16, 15, 15, 15, 16, 18, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 80 [17, 15, 16, 16, 16, 17, 18, 15, 15, 17, 15, 17, 17, 15, 20, 14, 16, 15, 16, 16, 15, 15, 16, 14, 17, 16, 16, 17, 16, 15, 15, 16, 16, 15, 16, 16, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 120 [16, 16, 19, 16, 16, 16, 15, 15, 16, 15, 14, 15, 18, 15, 15, 18, 15, 16, 17, 15, 17, 18, 15, 14, 17, 16, 16, 20, 14, 15, 15, 16, 16, 16, 15, 15, 19, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 160 [15, 15, 15, 20, 19, 16, 15, 17, 16, 17, 16, 15, 16, 15, 15, 16, 15, 17, 15, 14, 17, 16, 15, 15, 16, 15, 16, 15, 16, 17, 16, 14, 16, 20, 17, 18, 17, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 200 [16, 16, 16, 15, 15, 15, 16, 16, 15, 16, 14, 17, 15, 14, 16, 16, 16, 17, 14, 16, 18, 16, 13, 15, 15, 15, 17, 15, 17, 14, 15, 16, 16, 15, 16, 15, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 240 [17, 15, 16, 18, 15, 15, 17, 16, 16, 14, 18, 16, 18, 15, 19, 16, 18, 15, 16, 19, 16, 17, 18, 14, 16, 16, 16, 16, 15, 18, 17, 15, 15, 16, 15, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 280 [20, 16, 15, 16, 16, 16, 15, 18, 17, 17, 16, 16, 16, 16, 15, 16, 16, 16, 15, 17, 16, 15, 15, 15, 16, 16, 15, 15, 16, 17, 15, 15, 19, 15, 15, 15, 14, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 320 [16, 17, 19, 15, 17, 15, 16, 16, 16, 17, 17, 16, 15, 17, 16, 15, 19, 16, 17, 14, 15, 16, 16, 16, 15, 15, 14, 14, 14, 15, 17, 17, 14, 17, 15, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 360 [17, 15, 15, 15, 17, 15, 20, 16, 17, 16, 14, 15, 16, 15, 16, 14, 17, 15, 16, 15, 17, 16, 16, 15, 15, 18, 15, 16, 16, 16, 15, 15, 15, 15, 18, 14, 15, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 400 [14, 16, 16, 17, 15, 14, 18, 21, 16, 16, 16, 16, 15, 16, 15, 15, 15, 16, 15, 16, 16, 17, 14, 14, 15, 15, 17, 17, 16, 16, 15, 16, 16, 17, 18, 20, 14, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 531 440 [16, 14, 18, 16, 16, 18, 15, 15, 16, 15, 15, 15, 18, 15, 15, 17, 17, 15, 16, 19, 16, 15, 15, 19, 17, 17, 14, 15, 14, 15, 17, 15, 17, 19, 15, 15, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 493
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 531 480 [16, 15, 16, 15, 16, 19, 14, 15, 20, 14, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 493 * 493 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 532
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 0 [14, 17, 15, 16, 15, 17, 15, 17, 16, 15, 16, 14, 15, 16, 15, 14, 15, 17, 16, 16, 17, 15, 16, 15, 17, 16, 16, 18, 17, 16, 14, 17, 16, 15, 16, 16, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 40 [18, 15, 16, 15, 17, 15, 16, 16, 17, 14, 15, 16, 19, 16, 16, 16, 14, 16, 16, 15, 15, 15, 15, 15, 15, 16, 16, 15, 16, 14, 18, 15, 15, 17, 17, 19, 17, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 80 [18, 17, 18, 15, 15, 16, 17, 16, 15, 17, 17, 16, 16, 16, 16, 16, 15, 16, 16, 17, 17, 15, 13, 16, 16, 17, 15, 16, 16, 16, 15, 18, 14, 14, 17, 16, 14, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 120 [13, 16, 15, 14, 17, 18, 15, 17, 15, 16, 16, 16, 15, 17, 14, 15, 17, 13, 16, 19, 17, 17, 14, 19, 17, 16, 16, 16, 15, 17, 15, 16, 14, 15, 16, 17, 17, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 160 [15, 17, 21, 14, 15, 17, 18, 15, 14, 15, 15, 15, 16, 16, 15, 15, 15, 16, 14, 16, 14, 14, 15, 16, 16, 14, 14, 15, 16, 16, 16, 20, 15, 18, 16, 15, 18, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 200 [15, 16, 16, 15, 17, 17, 14, 15, 16, 18, 15, 18, 16, 15, 14, 15, 17, 18, 16, 17, 16, 16, 17, 16, 14, 16, 15, 17, 16, 18, 16, 15, 13, 18, 16, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 240 [14, 15, 14, 15, 14, 16, 16, 13, 15, 16, 14, 17, 16, 15, 16, 15, 14, 17, 15, 14, 15, 16, 16, 19, 14, 15, 16, 14, 16, 14, 16, 15, 16, 18, 16, 17, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 280 [20, 16, 16, 19, 16, 15, 18, 19, 16, 18, 16, 17, 16, 14, 16, 16, 15, 17, 15, 16, 18, 17, 16, 16, 17, 16, 14, 15, 15, 15, 15, 16, 15, 14, 17, 16, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 320 [16, 15, 17, 15, 16, 15, 15, 16, 15, 15, 16, 17, 17, 15, 16, 15, 14, 16, 17, 16, 16, 16, 16, 14, 16, 15, 16, 16, 15, 16, 14, 15, 16, 15, 13, 15, 15, 15, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 360 [15, 16, 16, 15, 16, 16, 15, 15, 15, 16, 15, 15, 14, 18, 16, 17, 16, 16, 14, 16, 15, 16, 15, 16, 15, 18, 16, 15, 15, 16, 15, 20, 16, 17, 15, 17, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 400 [16, 17, 17, 16, 16, 16, 15, 16, 18, 17, 18, 14, 18, 16, 15, 15, 16, 17, 16, 15, 17, 16, 14, 15, 14, 15, 15, 14, 15, 16, 16, 15, 16, 20, 15, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 532 440 [15, 20, 16, 15, 16, 15, 16, 14, 16, 16, 17, 15, 16, 17, 17, 17, 16, 15, 15, 17, 17, 16, 16, 21, 18, 15, 17, 16, 14, 17, 17, 15, 14, 14, 15, 16, 13, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 492
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 532 480 [16, 15, 14, 14, 16, 15, 15, 16, 15, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 492 * 492 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 533
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 0 [15, 16, 15, 15, 19, 15, 16, 16, 16, 17, 16, 20, 14, 15, 16, 15, 17, 15, 17, 14, 14, 15, 17, 16, 18, 15, 15, 16, 15, 15, 16, 16, 17, 15, 15, 17, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 40 [17, 16, 16, 17, 15, 18, 15, 18, 14, 16, 17, 15, 16, 15, 17, 17, 15, 16, 15, 15, 15, 14, 15, 15, 17, 16, 15, 16, 15, 15, 14, 15, 16, 16, 15, 15, 15, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 80 [16, 16, 19, 16, 17, 18, 16, 15, 14, 15, 18, 15, 14, 17, 16, 14, 15, 18, 16, 16, 18, 19, 18, 15, 17, 14, 17, 17, 14, 16, 16, 14, 16, 14, 18, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 120 [16, 14, 12, 16, 16, 15, 17, 17, 16, 18, 16, 16, 15, 16, 15, 15, 17, 16, 16, 17, 16, 15, 17, 16, 17, 17, 15, 17, 15, 15, 14, 18, 16, 16, 17, 15, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 160 [15, 18, 17, 20, 16, 18, 14, 17, 16, 15, 14, 15, 16, 17, 14, 15, 15, 16, 17, 16, 13, 16, 15, 15, 15, 14, 16, 14, 17, 14, 15, 17, 15, 15, 16, 15, 14, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 200 [17, 16, 15, 14, 16, 17, 15, 17, 19, 14, 16, 16, 18, 19, 16, 17, 16, 15, 16, 17, 15, 16, 17, 15, 15, 16, 15, 14, 17, 16, 16, 17, 14, 15, 18, 16, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 240 [15, 15, 18, 18, 15, 16, 17, 15, 15, 15, 15, 15, 16, 15, 15, 17, 16, 16, 16, 15, 17, 17, 16, 15, 17, 16, 16, 15, 16, 18, 15, 16, 16, 19, 17, 15, 17, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 280 [16, 19, 16, 20, 16, 15, 14, 16, 15, 19, 18, 16, 16, 15, 17, 17, 16, 15, 16, 16, 16, 18, 16, 15, 16, 13, 17, 14, 15, 15, 16, 15, 16, 17, 13, 17, 17, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 320 [15, 16, 17, 15, 15, 16, 16, 19, 17, 16, 16, 15, 15, 16, 16, 17, 15, 18, 20, 19, 16, 20, 17, 15, 17, 20, 16, 14, 17, 15, 16, 14, 14, 15, 19, 17, 15, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 360 [15, 15, 18, 16, 18, 14, 14, 18, 19, 14, 16, 16, 17, 17, 17, 15, 16, 16, 17, 17, 15, 17, 18, 15, 16, 19, 17, 16, 17, 15, 16, 17, 15, 15, 18, 16, 17, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 400 [14, 14, 16, 17, 14, 16, 18, 16, 15, 17, 16, 16, 17, 14, 14, 14, 17, 16, 14, 15, 16, 16, 18, 15, 17, 15, 18, 13, 14, 17, 13, 19, 15, 15, 15, 15, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 533 440 [16, 14, 17, 15, 16, 17, 14, 15, 14, 16, 15, 18, 16, 18, 15, 15, 16, 18, 15, 19, 17, 15, 14, 17, 16, 16, 17, 15, 16, 17, 18, 16, 19, 14, 18, 15, 15, 15, 15, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 491
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 533 480 [17, 16, 15, 17, 15, 15, 17, 17, 16, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 491 * 491 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 534
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 0 [17, 15, 14, 26, 18, 15, 15, 15, 16, 15, 18, 16, 17, 15, 16, 17, 16, 16, 15, 15, 16, 18, 16, 15, 16, 16, 14, 16, 16, 17, 16, 14, 15, 15, 14, 15, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 40 [16, 17, 16, 15, 15, 15, 17, 16, 15, 19, 15, 17, 15, 17, 16, 20, 16, 17, 19, 15, 16, 16, 16, 16, 16, 15, 15, 15, 15, 15, 16, 15, 15, 15, 15, 14, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 80 [15, 17, 15, 15, 15, 14, 16, 16, 15, 17, 15, 17, 16, 15, 15, 16, 16, 15, 15, 14, 17, 16, 17, 15, 18, 18, 15, 15, 15, 17, 17, 15, 15, 15, 16, 16, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 120 [18, 16, 16, 14, 15, 17, 16, 17, 14, 16, 16, 17, 16, 16, 15, 17, 14, 17, 14, 16, 17, 14, 18, 15, 16, 16, 16, 15, 16, 16, 16, 16, 17, 15, 15, 17, 18, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 160 [16, 15, 17, 16, 16, 17, 17, 17, 16, 18, 15, 15, 15, 17, 15, 17, 15, 14, 17, 15, 15, 14, 17, 15, 16, 14, 17, 21, 15, 14, 14, 16, 15, 18, 15, 16, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 200 [15, 17, 15, 15, 16, 17, 15, 14, 16, 15, 15, 15, 16, 15, 17, 15, 18, 15, 15, 18, 15, 17, 15, 15, 16, 14, 16, 17, 14, 15, 15, 21, 16, 14, 15, 15, 14, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 240 [16, 17, 15, 15, 17, 14, 14, 17, 16, 19, 17, 16, 16, 16, 15, 16, 14, 17, 14, 18, 14, 15, 16, 14, 18, 16, 17, 16, 14, 15, 15, 15, 15, 19, 17, 17, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 280 [17, 14, 15, 15, 19, 15, 16, 15, 16, 16, 16, 16, 17, 15, 16, 18, 16, 17, 15, 13, 17, 19, 16, 16, 14, 17, 15, 14, 16, 15, 16, 15, 16, 16, 17, 15, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 320 [19, 17, 14, 17, 17, 16, 15, 16, 14, 14, 14, 16, 15, 16, 17, 15, 15, 16, 14, 17, 14, 17, 14, 16, 17, 16, 15, 14, 15, 16, 14, 16, 16, 15, 17, 15, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 360 [14, 18, 15, 15, 15, 18, 17, 17, 16, 16, 17, 16, 15, 17, 16, 15, 15, 15, 18, 16, 15, 16, 16, 17, 16, 14, 16, 14, 16, 14, 15, 15, 14, 15, 16, 17, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 400 [15, 16, 15, 15, 15, 16, 16, 18, 15, 15, 17, 15, 16, 15, 16, 18, 15, 15, 15, 15, 15, 15, 22, 15, 16, 15, 16, 18, 14, 16, 15, 15, 17, 16, 16, 17, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 534 440 [18, 15, 17, 16, 15, 15, 16, 17, 16, 15, 16, 15, 15, 14, 15, 19, 17, 16, 17, 15, 18, 15, 15, 15, 15, 18, 18, 17, 16, 15, 16, 14, 16, 14, 15, 15, 16, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 490
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 534 480 [14, 16, 16, 17, 16, 20, 14, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 490 * 490 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 535
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 0 [16, 16, 16, 18, 15, 16, 14, 17, 15, 17, 15, 18, 16, 14, 17, 15, 16, 16, 15, 17, 17, 14, 15, 16, 15, 17, 16, 16, 16, 20, 14, 15, 15, 15, 16, 15, 15, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 40 [15, 15, 16, 15, 17, 16, 16, 17, 14, 16, 16, 14, 14, 17, 15, 16, 16, 19, 15, 15, 15, 16, 16, 15, 17, 16, 15, 15, 15, 15, 17, 14, 17, 16, 16, 17, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 80 [16, 15, 14, 15, 16, 16, 14, 17, 13, 17, 16, 14, 15, 15, 16, 15, 15, 16, 15, 18, 16, 19, 15, 15, 20, 16, 14, 15, 18, 14, 15, 15, 16, 15, 15, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 120 [16, 16, 15, 17, 17, 18, 17, 16, 15, 19, 20, 16, 17, 16, 17, 17, 16, 16, 15, 15, 15, 16, 16, 19, 15, 16, 17, 15, 15, 16, 16, 15, 15, 15, 14, 16, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 160 [16, 15, 15, 16, 18, 15, 15, 14, 16, 19, 15, 17, 17, 15, 16, 16, 15, 16, 17, 16, 17, 15, 17, 17, 16, 16, 15, 17, 15, 15, 16, 18, 16, 16, 17, 14, 17, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 200 [16, 16, 15, 17, 17, 14, 16, 15, 15, 16, 20, 16, 16, 16, 16, 17, 16, 17, 15, 14, 14, 17, 16, 16, 17, 15, 15, 17, 19, 17, 15, 14, 15, 15, 17, 18, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 240 [15, 17, 15, 16, 16, 16, 20, 15, 16, 16, 17, 18, 17, 15, 15, 15, 15, 16, 15, 15, 15, 17, 17, 15, 15, 17, 15, 16, 15, 18, 16, 17, 15, 17, 17, 15, 17, 14, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 280 [14, 17, 19, 15, 15, 17, 18, 15, 15, 16, 15, 18, 14, 15, 17, 19, 16, 17, 15, 16, 14, 16, 15, 16, 16, 17, 16, 17, 17, 17, 16, 16, 17, 15, 16, 16, 18, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 320 [19, 15, 15, 15, 15, 15, 17, 15, 19, 16, 16, 18, 17, 14, 16, 17, 16, 15, 16, 16, 17, 14, 16, 18, 15, 15, 16, 16, 18, 15, 15, 16, 18, 14, 16, 17, 14, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 360 [15, 14, 15, 15, 17, 17, 18, 16, 18, 15, 18, 14, 16, 15, 19, 17, 16, 18, 17, 14, 16, 15, 14, 16, 18, 15, 16, 17, 16, 16, 18, 15, 15, 16, 16, 16, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 400 [17, 15, 13, 17, 18, 15, 17, 19, 17, 15, 17, 15, 15, 15, 15, 16, 16, 15, 15, 16, 18, 16, 17, 20, 15, 16, 17, 16, 18, 15, 15, 15, 16, 16, 17, 16, 15, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 535 440 [16, 15, 15, 15, 15, 15, 17, 15, 15, 14, 15, 15, 15, 15, 16, 17, 16, 15, 15, 16, 14, 17, 17, 14, 17, 15, 14, 17, 14, 15, 15, 16, 14, 16, 15, 14, 17, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 488
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 535 480 [15, 16, 15, 15, 17, 14, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 488 * 488 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 536
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 0 [19, 16, 15, 15, 16, 14, 17, 16, 16, 17, 16, 16, 17, 15, 15, 15, 19, 17, 14, 16, 16, 15, 15, 14, 16, 14, 16, 14, 15, 14, 17, 15, 15, 14, 15, 15, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 40 [18, 14, 15, 17, 14, 14, 14, 15, 16, 21, 18, 15, 17, 17, 16, 16, 17, 16, 17, 18, 16, 17, 15, 16, 16, 16, 15, 15, 16, 14, 16, 16, 15, 20, 16, 14, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 80 [15, 14, 17, 16, 14, 16, 15, 15, 16, 16, 15, 15, 19, 19, 17, 16, 16, 16, 17, 15, 19, 16, 16, 16, 16, 15, 14, 17, 18, 18, 16, 16, 15, 20, 17, 15, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 120 [16, 15, 15, 17, 16, 15, 15, 15, 15, 18, 17, 15, 15, 15, 18, 16, 15, 16, 15, 16, 19, 15, 16, 14, 16, 14, 14, 16, 17, 15, 13, 14, 17, 18, 17, 14, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 160 [15, 16, 16, 17, 16, 16, 15, 16, 17, 13, 15, 17, 15, 15, 16, 17, 16, 15, 16, 15, 19, 16, 17, 17, 17, 19, 16, 16, 14, 21, 16, 16, 16, 16, 15, 16, 15, 13, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 200 [15, 16, 15, 16, 14, 15, 15, 15, 18, 14, 16, 16, 15, 15, 17, 16, 15, 15, 15, 14, 15, 14, 17, 14, 14, 18, 16, 16, 14, 14, 13, 14, 15, 19, 19, 15, 18, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 240 [15, 16, 15, 15, 23, 15, 16, 17, 15, 17, 15, 16, 15, 15, 15, 15, 15, 16, 15, 15, 15, 16, 16, 17, 13, 16, 15, 14, 15, 16, 15, 17, 16, 15, 15, 15, 17, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 280 [14, 16, 15, 17, 15, 15, 15, 16, 18, 14, 15, 14, 15, 18, 16, 17, 15, 16, 15, 14, 14, 17, 16, 17, 16, 17, 13, 18, 17, 14, 17, 16, 16, 15, 18, 18, 17, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 320 [17, 14, 17, 15, 18, 14, 16, 15, 15, 14, 17, 15, 15, 18, 15, 16, 16, 15, 14, 17, 14, 17, 14, 20, 18, 16, 17, 16, 15, 18, 18, 14, 16, 16, 16, 15, 16, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 360 [20, 13, 15, 18, 16, 16, 17, 15, 15, 18, 16, 13, 16, 15, 17, 17, 16, 14, 15, 15, 14, 19, 15, 15, 16, 16, 14, 15, 14, 15, 16, 15, 15, 15, 15, 18, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 400 [15, 15, 19, 16, 17, 16, 17, 15, 16, 17, 20, 16, 18, 14, 14, 16, 15, 18, 18, 16, 16, 15, 14, 16, 15, 15, 16, 16, 14, 14, 16, 15, 14, 15, 17, 16, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 536 440 [14, 15, 17, 16, 15, 16, 17, 15, 17, 15, 16, 14, 15, 15, 16, 14, 14, 15, 16, 15, 15, 16, 16, 15, 16, 15, 16, 15, 14, 17, 16, 16, 18, 15, 14, 16, 17, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 487
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 536 480 [15, 16, 15, 18, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 487 * 487 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
