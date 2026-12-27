import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL40 : List Nat := [594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604]

set_option maxHeartbeats 0 in
theorem rowsOK40 : ∀ t ∈ rowsL40, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 594
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 594 0 [16, 14, 15, 15, 16, 16, 16, 15, 18, 15, 15, 17, 14, 19, 16, 17, 19, 15, 16, 17, 17, 15, 17, 15, 17, 16, 17, 16, 15, 17, 16, 16, 16, 15, 17, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 594 40 [15, 16, 15, 16, 15, 17, 16, 16, 15, 17, 15, 15, 17, 17, 16, 18, 18, 17, 17, 16, 15, 16, 16, 17, 15, 17, 15, 17, 18, 15, 14, 18, 15, 14, 16, 16, 15, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 594 80 [15, 15, 17, 17, 15, 15, 16, 15, 15, 17, 16, 16, 16, 16, 16, 16, 20, 16, 16, 15, 15, 16, 15, 17, 14, 17, 17, 15, 16, 14, 14, 17, 17, 15, 16, 17, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 594 120 [17, 15, 14, 15, 17, 15, 16, 15, 15, 22, 15, 15, 15, 17, 16, 16, 16, 16, 16, 16, 17, 14, 15, 17, 16, 16, 14, 16, 16, 15, 16, 17, 17, 16, 16, 15, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 594 160 [16, 15, 18, 15, 16, 15, 15, 15, 17, 16, 15, 15, 15, 15, 15, 17, 17, 16, 15, 16, 14, 16, 16, 14, 14, 16, 15, 18, 16, 15, 16, 17, 16, 16, 15, 14, 15, 15, 13, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 594 200 [15, 17, 19, 15, 16, 16, 15, 15, 16, 16, 15, 15, 15, 15, 18, 16, 15, 15, 16, 16, 15, 15, 16, 15, 15, 17, 16, 14, 17, 14, 16, 14, 16, 16, 16, 14, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 594 240 [15, 16, 16, 16, 15, 15, 17, 14, 15, 15, 15, 17, 15, 15, 17, 15, 15, 15, 16, 16, 16, 14, 18, 16, 16, 16, 15, 15, 15, 16, 20, 17, 16, 15, 15, 15, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 594 280 [18, 16, 15, 17, 15, 18, 16, 15, 16, 17, 15, 15, 16, 15, 15, 16, 16, 16, 16, 15, 19, 18, 14, 15, 14, 14, 14, 15, 15, 14, 14, 19, 17, 15, 23, 15, 18, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 594 320 [16, 16, 15, 15, 16, 18, 15, 15, 18, 16, 18, 15, 16, 18, 17, 15, 17, 15, 16, 15, 16, 16, 16, 17, 18, 15, 15, 15, 15, 19, 17, 14, 18, 15, 17, 16, 16, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 594 360 [17, 15, 17, 16, 16, 15, 15, 16, 14, 15, 15, 15, 15, 15, 18, 15, 15, 17, 16, 20, 15, 17, 17, 16, 16, 15, 16, 15, 15, 16, 15, 18, 15, 18, 17, 16, 15, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 415
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 594 400 [15, 14, 16, 17, 19, 16, 22, 16, 18, 17, 15, 18, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 415 * 415 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 595
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 595 0 [17, 14, 15, 17, 16, 17, 15, 16, 16, 16, 15, 16, 18, 18, 16, 19, 15, 14, 16, 14, 17, 15, 16, 16, 15, 13, 17, 18, 16, 15, 16, 18, 18, 15, 17, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 595 40 [17, 16, 14, 15, 15, 16, 15, 16, 16, 16, 14, 15, 16, 15, 20, 16, 16, 15, 16, 15, 16, 21, 14, 15, 16, 17, 18, 17, 18, 16, 14, 15, 15, 17, 15, 16, 16, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 595 80 [14, 18, 15, 16, 14, 15, 15, 16, 15, 14, 16, 15, 18, 15, 16, 16, 18, 15, 14, 14, 16, 17, 17, 15, 16, 15, 16, 16, 16, 15, 16, 15, 15, 15, 15, 16, 14, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 595 120 [14, 17, 17, 15, 18, 16, 16, 17, 15, 17, 16, 16, 16, 16, 16, 16, 15, 16, 15, 17, 15, 16, 17, 15, 16, 16, 15, 14, 16, 16, 15, 16, 15, 15, 15, 16, 14, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 595 160 [14, 14, 15, 17, 16, 16, 18, 15, 15, 14, 15, 16, 15, 14, 16, 15, 16, 14, 18, 17, 16, 13, 14, 19, 14, 14, 15, 16, 15, 15, 15, 14, 16, 16, 13, 16, 19, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 595 200 [14, 16, 18, 16, 18, 15, 16, 16, 17, 18, 17, 15, 16, 16, 17, 14, 15, 17, 14, 15, 17, 15, 16, 16, 16, 14, 16, 15, 14, 16, 15, 17, 17, 14, 17, 16, 14, 17, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 595 240 [15, 18, 14, 17, 18, 15, 14, 17, 16, 17, 15, 15, 15, 16, 16, 15, 16, 17, 15, 17, 17, 14, 16, 16, 16, 15, 15, 15, 15, 18, 16, 14, 16, 15, 16, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 595 280 [14, 15, 15, 15, 16, 16, 15, 16, 14, 15, 17, 15, 17, 17, 14, 16, 17, 15, 15, 17, 16, 17, 18, 16, 15, 18, 18, 15, 17, 17, 17, 15, 14, 16, 15, 19, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 595 320 [15, 15, 17, 20, 14, 17, 15, 19, 15, 14, 15, 15, 15, 14, 17, 15, 16, 16, 16, 14, 19, 18, 15, 14, 15, 18, 16, 14, 17, 17, 15, 16, 18, 15, 15, 16, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 595 360 [15, 17, 18, 19, 15, 14, 18, 14, 15, 16, 16, 19, 15, 14, 15, 18, 15, 15, 17, 17, 16, 17, 15, 15, 16, 14, 16, 16, 15, 15, 15, 17, 16, 16, 17, 15, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 413
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 595 400 [17, 16, 16, 15, 16, 15, 17, 15, 14, 17, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 413 * 413 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 596
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 596 0 [17, 16, 15, 17, 16, 15, 18, 16, 15, 14, 15, 16, 13, 16, 18, 14, 16, 14, 17, 15, 15, 15, 14, 16, 14, 16, 16, 16, 14, 17, 15, 17, 15, 15, 16, 17, 14, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 596 40 [15, 17, 16, 15, 17, 15, 15, 16, 14, 16, 16, 18, 18, 20, 15, 18, 14, 16, 17, 17, 16, 17, 18, 17, 15, 15, 16, 16, 15, 19, 15, 16, 16, 16, 15, 18, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 596 80 [18, 16, 16, 15, 17, 15, 14, 16, 14, 16, 16, 15, 15, 17, 16, 16, 15, 14, 16, 16, 15, 14, 17, 15, 14, 15, 17, 17, 15, 14, 17, 16, 15, 16, 18, 19, 16, 16, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 596 120 [21, 16, 17, 17, 16, 15, 15, 15, 18, 15, 18, 16, 17, 16, 15, 14, 16, 16, 17, 15, 18, 19, 18, 16, 16, 14, 14, 14, 18, 15, 19, 15, 16, 17, 16, 17, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 596 160 [16, 16, 15, 17, 15, 15, 15, 17, 14, 15, 16, 15, 15, 15, 17, 16, 19, 14, 18, 16, 15, 15, 18, 15, 16, 15, 16, 17, 18, 17, 16, 15, 15, 15, 15, 16, 13, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 596 200 [15, 15, 16, 16, 17, 14, 16, 17, 14, 15, 16, 14, 15, 18, 15, 16, 18, 16, 16, 14, 14, 15, 15, 16, 17, 15, 16, 16, 15, 14, 15, 15, 14, 17, 15, 17, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 596 240 [16, 18, 17, 17, 15, 16, 18, 16, 16, 15, 15, 16, 17, 16, 16, 19, 14, 16, 15, 18, 15, 15, 15, 16, 15, 16, 13, 15, 15, 16, 16, 19, 15, 18, 16, 17, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 596 280 [14, 16, 15, 14, 16, 18, 16, 16, 16, 15, 15, 15, 15, 16, 18, 15, 15, 16, 17, 15, 14, 16, 18, 16, 16, 18, 17, 17, 16, 17, 14, 14, 15, 16, 14, 15, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 596 320 [15, 18, 17, 16, 18, 18, 17, 14, 21, 20, 14, 17, 17, 17, 16, 18, 14, 17, 14, 16, 16, 15, 19, 22, 15, 15, 15, 15, 15, 15, 15, 16, 15, 14, 14, 17, 20, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 596 360 [16, 15, 16, 15, 16, 16, 17, 16, 15, 16, 19, 17, 15, 15, 17, 17, 15, 17, 15, 15, 17, 15, 14, 15, 17, 17, 14, 15, 15, 15, 18, 14, 15, 16, 15, 16, 14, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 412
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 596 400 [15, 15, 15, 19, 16, 18, 16, 15, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 412 * 412 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 597
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 597 0 [16, 15, 16, 16, 17, 16, 18, 16, 15, 17, 18, 15, 18, 14, 14, 18, 14, 17, 16, 16, 14, 17, 16, 15, 14, 18, 16, 15, 14, 16, 15, 16, 15, 14, 17, 18, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 597 40 [15, 16, 16, 17, 16, 14, 16, 15, 14, 17, 16, 17, 18, 16, 15, 14, 16, 16, 16, 15, 17, 16, 14, 16, 16, 16, 14, 16, 16, 16, 16, 17, 15, 17, 18, 14, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 597 80 [15, 14, 15, 16, 16, 15, 15, 17, 17, 15, 15, 15, 16, 14, 15, 16, 15, 16, 14, 16, 15, 17, 16, 15, 15, 18, 16, 16, 15, 15, 16, 17, 15, 14, 17, 16, 18, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 597 120 [16, 16, 16, 16, 15, 17, 17, 13, 16, 17, 16, 15, 16, 17, 16, 14, 13, 14, 15, 18, 15, 17, 21, 16, 19, 16, 15, 17, 19, 15, 15, 14, 17, 17, 18, 16, 17, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 597 160 [15, 15, 18, 14, 17, 18, 15, 17, 16, 14, 20, 15, 14, 18, 17, 18, 15, 15, 14, 15, 16, 17, 15, 15, 16, 16, 17, 17, 14, 14, 17, 16, 16, 17, 15, 16, 16, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 597 200 [17, 15, 17, 16, 14, 19, 18, 16, 16, 14, 16, 14, 15, 17, 18, 15, 16, 17, 16, 15, 16, 19, 16, 15, 17, 15, 14, 15, 16, 16, 14, 16, 15, 16, 16, 16, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 597 240 [15, 16, 17, 14, 16, 14, 16, 15, 15, 15, 18, 17, 16, 15, 15, 18, 17, 19, 15, 15, 15, 15, 16, 17, 16, 16, 15, 17, 17, 16, 15, 17, 16, 16, 17, 15, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 597 280 [15, 15, 17, 16, 18, 15, 16, 15, 15, 16, 16, 16, 17, 16, 18, 16, 17, 17, 16, 15, 13, 15, 17, 16, 16, 15, 15, 16, 15, 16, 13, 15, 16, 16, 15, 19, 16, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 597 320 [17, 16, 18, 15, 16, 15, 15, 17, 14, 16, 19, 17, 15, 14, 16, 15, 15, 15, 15, 15, 15, 16, 15, 15, 16, 17, 15, 19, 17, 18, 15, 16, 15, 16, 17, 16, 17, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 597 360 [16, 19, 18, 15, 16, 16, 16, 17, 15, 19, 16, 15, 15, 16, 16, 18, 16, 16, 17, 16, 15, 15, 15, 15, 17, 16, 15, 17, 16, 14, 15, 21, 17, 15, 14, 14, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 410
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 597 400 [17, 16, 15, 14, 14, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 410 * 410 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 598
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 598 0 [19, 16, 16, 16, 15, 16, 15, 16, 16, 15, 15, 16, 17, 17, 16, 16, 14, 16, 17, 15, 15, 17, 14, 17, 16, 15, 16, 15, 16, 15, 19, 16, 15, 16, 16, 16, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 598 40 [16, 18, 16, 16, 16, 17, 16, 14, 17, 16, 15, 15, 14, 19, 16, 15, 15, 17, 15, 15, 14, 16, 16, 15, 15, 15, 15, 14, 16, 19, 15, 15, 15, 16, 17, 14, 17, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 598 80 [16, 15, 17, 15, 15, 16, 17, 16, 18, 19, 14, 16, 16, 17, 16, 14, 16, 18, 15, 17, 15, 15, 15, 17, 14, 14, 16, 15, 17, 15, 15, 16, 15, 19, 21, 15, 14, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 598 120 [15, 16, 14, 15, 15, 14, 18, 15, 14, 17, 17, 14, 15, 15, 15, 16, 16, 17, 15, 17, 15, 16, 16, 15, 15, 17, 17, 14, 15, 15, 15, 15, 18, 15, 18, 15, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 598 160 [16, 15, 16, 15, 15, 17, 14, 15, 18, 19, 15, 15, 17, 16, 18, 16, 16, 15, 17, 15, 19, 15, 16, 14, 17, 14, 16, 17, 15, 15, 15, 17, 16, 15, 18, 15, 17, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 598 200 [17, 17, 18, 16, 15, 15, 15, 15, 14, 15, 15, 16, 15, 16, 16, 14, 16, 17, 15, 16, 16, 17, 17, 16, 16, 16, 18, 16, 16, 15, 15, 18, 15, 16, 15, 16, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 598 240 [14, 17, 15, 15, 17, 17, 16, 15, 16, 15, 16, 16, 15, 14, 16, 17, 16, 17, 14, 15, 17, 16, 16, 16, 15, 17, 17, 16, 16, 17, 17, 16, 16, 15, 16, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 598 280 [18, 15, 16, 16, 16, 17, 19, 17, 15, 15, 16, 14, 16, 15, 15, 15, 15, 17, 15, 14, 16, 16, 17, 17, 16, 16, 15, 16, 16, 16, 17, 14, 16, 16, 16, 18, 16, 19, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 598 320 [16, 15, 16, 14, 15, 16, 17, 15, 18, 16, 16, 17, 15, 16, 15, 15, 16, 16, 17, 14, 15, 16, 15, 20, 17, 16, 16, 18, 14, 16, 14, 16, 18, 16, 14, 16, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 598 360 [14, 16, 14, 15, 16, 18, 16, 15, 14, 16, 19, 16, 15, 16, 16, 14, 15, 17, 17, 15, 18, 16, 16, 18, 17, 17, 16, 18, 16, 17, 15, 17, 18, 15, 16, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 409
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 598 400 [15, 16, 17, 14, 19, 16, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 409 * 409 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 599
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 599 0 [16, 16, 16, 15, 17, 15, 16, 14, 16, 16, 16, 16, 15, 16, 18, 14, 17, 16, 16, 17, 15, 16, 17, 15, 16, 14, 17, 15, 16, 15, 17, 18, 18, 17, 15, 16, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 599 40 [17, 15, 16, 15, 15, 16, 17, 16, 15, 16, 14, 17, 16, 15, 17, 17, 15, 18, 15, 18, 15, 14, 15, 15, 17, 16, 14, 16, 17, 15, 15, 15, 15, 17, 18, 17, 14, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 599 80 [15, 16, 14, 16, 15, 18, 16, 15, 16, 15, 16, 17, 15, 16, 17, 19, 16, 14, 15, 17, 16, 15, 16, 16, 14, 17, 16, 14, 17, 16, 17, 16, 15, 17, 14, 15, 14, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 599 120 [16, 16, 15, 16, 14, 15, 16, 15, 14, 16, 15, 19, 15, 15, 16, 16, 18, 15, 15, 15, 18, 16, 15, 16, 17, 15, 16, 16, 15, 16, 15, 18, 18, 18, 16, 16, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 599 160 [17, 20, 15, 19, 16, 15, 16, 15, 14, 16, 15, 16, 16, 15, 15, 17, 17, 13, 16, 16, 15, 16, 15, 16, 17, 19, 16, 17, 14, 16, 13, 15, 15, 15, 17, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 599 200 [15, 17, 17, 18, 15, 17, 16, 16, 16, 16, 16, 15, 17, 19, 18, 17, 16, 19, 16, 14, 17, 17, 18, 15, 17, 16, 16, 15, 16, 15, 16, 15, 16, 14, 16, 15, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 599 240 [16, 15, 16, 17, 14, 15, 14, 16, 17, 15, 16, 18, 15, 16, 15, 15, 16, 14, 17, 14, 16, 17, 15, 16, 16, 17, 16, 16, 17, 15, 17, 16, 16, 15, 16, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 599 280 [14, 16, 15, 16, 15, 16, 15, 15, 15, 16, 16, 17, 17, 16, 15, 16, 14, 16, 15, 13, 17, 15, 18, 14, 16, 17, 16, 17, 15, 16, 14, 17, 15, 18, 15, 16, 13, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 599 320 [16, 15, 15, 15, 16, 17, 17, 16, 18, 18, 17, 16, 16, 15, 16, 17, 17, 15, 15, 15, 17, 16, 15, 14, 19, 17, 17, 14, 16, 15, 14, 15, 17, 15, 15, 19, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 599 360 [13, 14, 15, 19, 16, 15, 15, 20, 17, 14, 14, 14, 14, 14, 19, 17, 17, 15, 16, 17, 15, 16, 15, 16, 16, 17, 16, 14, 17, 16, 17, 14, 15, 19, 14, 18, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 407
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 599 400 [16, 18, 13, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 407 * 407 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 600
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 600 0 [15, 16, 16, 16, 14, 15, 16, 15, 16, 16, 16, 16, 16, 16, 15, 16, 17, 18, 15, 14, 18, 16, 16, 15, 15, 16, 16, 17, 14, 15, 17, 17, 19, 15, 16, 16, 17, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 600 40 [16, 15, 15, 16, 15, 14, 15, 15, 16, 15, 19, 17, 16, 15, 17, 16, 13, 17, 16, 16, 16, 16, 16, 20, 15, 21, 14, 16, 15, 15, 16, 15, 17, 16, 17, 16, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 600 80 [15, 15, 16, 15, 15, 15, 15, 17, 18, 15, 16, 17, 18, 15, 17, 18, 16, 15, 17, 15, 15, 16, 16, 14, 17, 16, 16, 16, 16, 17, 15, 15, 16, 16, 16, 15, 17, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 600 120 [17, 16, 15, 17, 15, 16, 14, 15, 21, 15, 16, 16, 14, 17, 15, 15, 18, 15, 15, 15, 15, 15, 16, 15, 14, 17, 15, 17, 17, 16, 16, 15, 17, 15, 14, 18, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 600 160 [15, 15, 17, 15, 15, 18, 14, 16, 15, 15, 16, 14, 15, 18, 18, 16, 14, 15, 14, 16, 17, 16, 15, 16, 17, 15, 17, 15, 17, 17, 16, 15, 16, 15, 18, 15, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 600 200 [17, 18, 15, 15, 15, 14, 14, 14, 15, 15, 15, 17, 15, 15, 17, 14, 16, 17, 16, 15, 15, 15, 17, 17, 16, 15, 18, 18, 17, 17, 15, 17, 18, 15, 15, 16, 17, 15, 14, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 600 240 [18, 16, 16, 18, 15, 16, 16, 17, 15, 14, 15, 13, 15, 17, 16, 16, 15, 15, 17, 15, 17, 15, 15, 16, 16, 18, 14, 15, 15, 16, 18, 16, 16, 16, 15, 16, 16, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 600 280 [17, 15, 14, 19, 17, 15, 16, 15, 14, 16, 15, 14, 17, 14, 16, 17, 15, 15, 16, 16, 16, 15, 16, 15, 14, 15, 15, 15, 17, 16, 14, 15, 16, 14, 16, 14, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 600 320 [16, 15, 15, 15, 16, 15, 16, 15, 16, 18, 16, 15, 15, 15, 16, 15, 17, 15, 15, 17, 17, 20, 16, 19, 15, 18, 15, 15, 16, 21, 17, 15, 16, 16, 14, 19, 14, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 600 360 [16, 15, 14, 18, 16, 16, 14, 18, 15, 16, 18, 14, 18, 15, 16, 16, 16, 15, 18, 15, 16, 16, 15, 17, 15, 15, 15, 16, 18, 14, 16, 17, 16, 15, 15, 16, 15, 19, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 406
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 600 400 [17, 17, 16, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 406 * 406 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 601
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 601 0 [16, 14, 17, 17, 15, 18, 16, 14, 16, 16, 16, 16, 15, 15, 15, 16, 14, 16, 16, 15, 16, 16, 15, 16, 15, 16, 17, 17, 14, 16, 17, 15, 17, 16, 17, 15, 20, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 601 40 [15, 16, 16, 16, 17, 14, 16, 16, 15, 14, 14, 19, 15, 15, 16, 15, 17, 14, 16, 17, 17, 17, 16, 15, 17, 14, 16, 14, 16, 19, 17, 16, 18, 15, 17, 18, 18, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 601 80 [15, 17, 16, 14, 15, 15, 18, 14, 16, 14, 16, 14, 15, 17, 15, 14, 20, 15, 16, 17, 17, 13, 16, 15, 14, 15, 16, 16, 16, 16, 15, 19, 18, 16, 17, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 601 120 [16, 17, 16, 14, 17, 14, 14, 16, 16, 16, 17, 15, 15, 14, 16, 15, 15, 17, 16, 17, 14, 15, 17, 15, 15, 17, 15, 20, 17, 15, 15, 16, 15, 14, 16, 15, 17, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 601 160 [17, 14, 16, 18, 17, 15, 16, 17, 15, 17, 15, 15, 15, 16, 17, 19, 15, 14, 16, 16, 14, 17, 16, 17, 16, 17, 16, 14, 17, 15, 16, 18, 16, 15, 14, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 601 200 [16, 18, 14, 18, 14, 16, 17, 16, 16, 14, 16, 15, 17, 14, 14, 18, 16, 16, 17, 16, 15, 15, 16, 14, 15, 15, 15, 15, 13, 15, 17, 15, 16, 14, 16, 16, 18, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 601 240 [15, 15, 17, 15, 18, 17, 18, 16, 16, 15, 15, 17, 18, 16, 15, 15, 14, 16, 17, 18, 14, 17, 16, 15, 16, 15, 17, 18, 15, 16, 18, 17, 13, 16, 16, 14, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 601 280 [17, 16, 16, 17, 15, 18, 14, 17, 15, 16, 17, 16, 16, 15, 14, 17, 16, 16, 15, 16, 16, 17, 15, 15, 16, 18, 16, 16, 14, 14, 16, 18, 16, 15, 16, 16, 15, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 601 320 [16, 15, 17, 17, 14, 16, 17, 14, 16, 15, 18, 15, 15, 16, 17, 18, 14, 17, 14, 19, 16, 16, 15, 15, 14, 15, 17, 17, 17, 15, 16, 15, 16, 15, 16, 13, 17, 17, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 601 360 [15, 16, 15, 14, 15, 16, 16, 16, 16, 16, 15, 16, 15, 17, 16, 15, 18, 14, 17, 17, 16, 16, 14, 17, 16, 14, 14, 17, 19, 16, 17, 16, 15, 14, 17, 16, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 404
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 601 400 [15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 404 * 404 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 602
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 602 0 [19, 16, 16, 19, 20, 16, 16, 17, 14, 18, 15, 17, 17, 16, 16, 14, 19, 14, 16, 14, 17, 15, 16, 15, 15, 15, 17, 15, 17, 17, 15, 17, 15, 15, 16, 15, 16, 15, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 602 40 [18, 15, 17, 15, 16, 15, 15, 15, 15, 17, 15, 17, 17, 15, 14, 16, 15, 16, 16, 17, 16, 15, 15, 16, 16, 17, 16, 18, 14, 15, 16, 15, 17, 15, 17, 15, 14, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 602 80 [16, 15, 16, 15, 15, 18, 16, 18, 15, 18, 14, 15, 15, 16, 17, 15, 17, 16, 14, 17, 14, 17, 14, 18, 15, 14, 17, 14, 16, 16, 15, 18, 14, 17, 18, 17, 17, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 602 120 [17, 15, 13, 15, 16, 16, 16, 14, 17, 17, 17, 20, 16, 18, 19, 16, 15, 15, 16, 14, 14, 17, 16, 15, 14, 19, 14, 15, 16, 14, 15, 17, 15, 17, 15, 16, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 602 160 [16, 15, 17, 15, 17, 14, 16, 15, 18, 18, 16, 16, 15, 14, 16, 14, 15, 16, 17, 17, 16, 16, 15, 17, 16, 21, 15, 17, 16, 17, 15, 16, 16, 16, 22, 16, 16, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 602 200 [14, 16, 16, 15, 16, 17, 14, 16, 16, 18, 18, 17, 15, 14, 15, 16, 14, 15, 17, 15, 17, 17, 16, 17, 16, 15, 15, 15, 16, 16, 16, 17, 17, 16, 16, 16, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 602 240 [17, 15, 17, 16, 15, 15, 17, 16, 16, 16, 17, 15, 16, 16, 14, 16, 15, 17, 15, 14, 17, 17, 16, 15, 15, 16, 14, 14, 17, 17, 16, 14, 18, 14, 14, 15, 14, 13, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 602 280 [17, 16, 15, 15, 16, 16, 15, 15, 13, 16, 17, 16, 15, 18, 15, 16, 17, 15, 15, 17, 16, 17, 16, 17, 16, 21, 16, 17, 16, 17, 16, 16, 16, 15, 16, 14, 19, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 602 320 [16, 17, 16, 14, 16, 14, 15, 17, 16, 15, 16, 17, 15, 16, 17, 15, 17, 16, 18, 15, 15, 15, 14, 14, 17, 17, 16, 17, 15, 14, 16, 17, 17, 16, 17, 15, 16, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 602 360 [16, 15, 17, 15, 18, 16, 17, 14, 15, 18, 18, 16, 18, 15, 15, 16, 15, 16, 16, 16, 14, 15, 16, 15, 18, 15, 15, 14, 15, 14, 15, 16, 15, 15, 15, 15, 17, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 403
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 602 400 [15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 403 * 403 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 603
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 603 0 [14, 15, 16, 16, 16, 16, 14, 16, 15, 15, 14, 15, 14, 17, 21, 17, 16, 15, 14, 15, 15, 14, 16, 18, 14, 15, 15, 16, 16, 17, 16, 16, 15, 15, 15, 17, 19, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 603 40 [15, 16, 17, 18, 15, 16, 16, 15, 17, 16, 16, 15, 19, 14, 16, 19, 17, 16, 16, 17, 14, 15, 15, 16, 16, 16, 17, 15, 17, 15, 16, 16, 16, 16, 16, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 603 80 [17, 16, 14, 15, 15, 16, 16, 16, 15, 15, 16, 15, 18, 16, 16, 16, 14, 17, 15, 15, 16, 16, 16, 15, 15, 15, 16, 16, 18, 19, 15, 15, 14, 18, 14, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 603 120 [18, 15, 16, 20, 16, 15, 16, 17, 17, 17, 16, 18, 15, 15, 16, 17, 16, 16, 17, 18, 20, 16, 16, 15, 17, 15, 15, 16, 16, 16, 15, 16, 17, 15, 15, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 603 160 [18, 16, 15, 16, 16, 17, 15, 14, 19, 16, 17, 16, 15, 15, 18, 15, 17, 16, 18, 15, 16, 16, 16, 14, 17, 17, 18, 15, 15, 16, 15, 14, 15, 16, 16, 15, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 603 200 [17, 14, 17, 17, 15, 15, 14, 15, 17, 17, 16, 17, 15, 17, 15, 17, 14, 17, 15, 16, 15, 20, 16, 15, 16, 20, 17, 14, 16, 17, 16, 17, 16, 17, 14, 18, 15, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 603 240 [17, 16, 16, 15, 15, 14, 16, 17, 18, 18, 16, 16, 15, 18, 14, 16, 15, 16, 16, 17, 15, 16, 16, 16, 15, 16, 16, 14, 17, 15, 16, 17, 15, 16, 16, 17, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 603 280 [16, 15, 16, 16, 16, 15, 16, 16, 15, 15, 18, 15, 17, 15, 16, 16, 15, 15, 16, 15, 16, 16, 15, 18, 16, 16, 15, 16, 18, 16, 16, 16, 17, 18, 16, 15, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 603 320 [15, 15, 16, 19, 17, 15, 15, 16, 16, 15, 18, 16, 16, 15, 16, 16, 15, 16, 14, 17, 17, 17, 15, 15, 15, 15, 14, 17, 14, 15, 16, 15, 19, 15, 17, 17, 15, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 603 360 [16, 15, 15, 15, 15, 16, 16, 15, 15, 16, 15, 17, 15, 17, 16, 15, 14, 14, 16, 17, 15, 15, 19, 17, 15, 14, 15, 17, 16, 15, 17, 18, 18, 16, 15, 15, 21, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 401
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 603 400 [15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 401 * 401 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 604
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 604 0 [15, 16, 15, 16, 16, 15, 15, 16, 16, 17, 15, 14, 17, 16, 17, 18, 16, 16, 19, 15, 17, 14, 17, 18, 16, 15, 17, 15, 16, 16, 16, 17, 15, 15, 17, 16, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 604 40 [17, 19, 17, 17, 15, 18, 14, 18, 15, 14, 14, 16, 16, 15, 17, 16, 15, 17, 17, 15, 14, 17, 15, 14, 17, 16, 15, 15, 16, 15, 15, 15, 16, 17, 16, 17, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 604 80 [16, 17, 15, 14, 15, 16, 15, 15, 16, 16, 16, 15, 16, 15, 18, 18, 15, 15, 16, 15, 14, 17, 16, 15, 16, 14, 16, 15, 16, 16, 14, 14, 15, 17, 16, 17, 14, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 604 120 [14, 15, 15, 16, 15, 15, 16, 14, 14, 15, 17, 15, 16, 16, 14, 15, 16, 18, 16, 17, 15, 16, 16, 14, 16, 16, 15, 15, 20, 16, 18, 14, 16, 17, 16, 16, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 604 160 [19, 15, 15, 16, 15, 15, 15, 16, 16, 15, 16, 16, 14, 18, 16, 16, 15, 17, 19, 17, 16, 16, 15, 16, 16, 18, 16, 15, 16, 15, 20, 15, 16, 15, 14, 16, 17, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 604 200 [17, 18, 16, 20, 14, 16, 16, 16, 16, 16, 17, 16, 15, 16, 16, 16, 15, 15, 17, 17, 14, 16, 17, 15, 17, 15, 17, 14, 15, 15, 16, 16, 15, 15, 16, 16, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 604 240 [15, 19, 14, 16, 14, 15, 15, 16, 15, 16, 15, 15, 17, 16, 15, 15, 14, 17, 17, 15, 15, 16, 17, 16, 17, 17, 14, 15, 15, 16, 17, 17, 18, 15, 17, 17, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 604 280 [16, 15, 16, 14, 14, 17, 14, 17, 15, 17, 15, 18, 16, 14, 16, 16, 14, 16, 18, 15, 16, 17, 14, 18, 15, 19, 15, 14, 18, 17, 15, 15, 15, 16, 16, 17, 16, 13, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 604 320 [16, 16, 15, 18, 17, 15, 16, 16, 16, 15, 18, 17, 15, 16, 14, 15, 15, 16, 16, 17, 17, 19, 14, 16, 15, 15, 16, 17, 17, 16, 17, 15, 15, 17, 14, 20, 14, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 604 360 [17, 17, 17, 14, 14, 15, 14, 17, 15, 16, 16, 18, 15, 16, 17, 17, 18, 15, 15, 15, 15, 16, 17, 15, 16, 15, 19, 14, 14, 15, 16, 15, 16, 17, 17, 15, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 400 * 400 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
