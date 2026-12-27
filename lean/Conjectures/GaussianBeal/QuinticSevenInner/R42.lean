import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL42 : List Nat := [616, 617, 618, 619, 620, 621, 622, 623, 624, 625, 626]

set_option maxHeartbeats 0 in
theorem rowsOK42 : ∀ t ∈ rowsL42, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 616
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 616 0 [17, 15, 15, 16, 16, 16, 14, 15, 16, 16, 15, 15, 14, 15, 17, 15, 17, 15, 16, 16, 17, 14, 15, 16, 21, 16, 18, 16, 17, 15, 18, 15, 16, 15, 16, 19, 14, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 616 40 [14, 17, 16, 18, 14, 17, 15, 15, 16, 14, 14, 16, 16, 16, 16, 16, 15, 15, 17, 18, 15, 16, 14, 15, 15, 17, 14, 16, 18, 15, 15, 16, 14, 16, 17, 14, 14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 616 80 [15, 16, 15, 15, 18, 14, 16, 17, 16, 15, 15, 15, 16, 15, 16, 16, 18, 19, 16, 17, 14, 14, 18, 17, 14, 16, 15, 14, 16, 15, 15, 14, 17, 16, 16, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 616 120 [14, 15, 17, 15, 16, 16, 20, 16, 15, 18, 17, 15, 17, 15, 18, 16, 16, 14, 17, 17, 16, 15, 17, 14, 15, 16, 17, 15, 15, 17, 16, 15, 16, 16, 15, 16, 15, 19, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 616 160 [18, 15, 15, 19, 16, 18, 15, 16, 14, 17, 17, 17, 15, 17, 15, 16, 16, 15, 16, 16, 15, 15, 14, 14, 15, 14, 15, 15, 17, 16, 18, 15, 16, 17, 16, 14, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 616 200 [15, 16, 17, 16, 15, 15, 16, 16, 16, 16, 17, 16, 15, 17, 16, 16, 16, 16, 17, 17, 17, 15, 15, 15, 15, 17, 17, 15, 16, 16, 17, 15, 14, 15, 16, 15, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 616 240 [17, 15, 16, 17, 15, 15, 16, 16, 17, 15, 15, 14, 16, 17, 15, 14, 14, 15, 15, 16, 18, 16, 16, 16, 17, 15, 16, 15, 15, 16, 17, 15, 17, 17, 17, 15, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 616 280 [15, 16, 21, 18, 14, 18, 19, 17, 18, 15, 16, 17, 18, 14, 16, 15, 16, 15, 15, 15, 17, 15, 16, 17, 15, 15, 15, 15, 14, 15, 15, 15, 15, 16, 18, 16, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 616 320 [16, 17, 17, 17, 16, 16, 14, 15, 17, 15, 17, 15, 17, 16, 15, 15, 16, 15, 15, 15, 16, 17, 16, 15, 14, 15, 18, 16, 16, 16, 16, 16, 16, 16, 14, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 381
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 616 360 [17, 17, 17, 14, 14, 17, 16, 15, 16, 16, 15, 15, 15, 15, 18, 15, 16, 15, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 381 * 381 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 617
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 617 0 [15, 17, 16, 14, 15, 16, 14, 18, 16, 17, 14, 14, 14, 18, 15, 16, 15, 17, 15, 18, 16, 14, 19, 14, 18, 16, 16, 16, 15, 18, 16, 21, 16, 14, 18, 16, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 617 40 [16, 17, 16, 14, 17, 16, 20, 16, 16, 16, 16, 16, 15, 19, 18, 16, 19, 15, 15, 17, 16, 13, 16, 16, 17, 13, 18, 17, 15, 16, 15, 17, 15, 16, 15, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 617 80 [16, 16, 15, 15, 16, 14, 16, 16, 17, 15, 14, 20, 18, 17, 14, 17, 15, 15, 15, 13, 15, 17, 16, 14, 15, 18, 18, 18, 18, 16, 17, 16, 15, 14, 15, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 617 120 [16, 18, 14, 15, 16, 15, 14, 17, 16, 16, 15, 15, 16, 15, 15, 17, 15, 18, 16, 16, 14, 16, 15, 16, 19, 14, 16, 19, 16, 17, 17, 17, 18, 15, 16, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 617 160 [15, 17, 16, 17, 16, 15, 18, 15, 17, 15, 15, 18, 15, 15, 16, 15, 18, 16, 15, 15, 17, 16, 15, 14, 16, 16, 16, 14, 16, 16, 15, 19, 15, 15, 16, 17, 15, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 617 200 [16, 15, 15, 16, 17, 16, 14, 15, 15, 15, 17, 15, 15, 17, 15, 16, 14, 16, 15, 15, 16, 15, 15, 15, 17, 16, 15, 14, 16, 16, 16, 17, 16, 14, 16, 17, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 617 240 [15, 15, 15, 16, 15, 16, 15, 16, 15, 17, 15, 16, 15, 16, 15, 15, 18, 17, 15, 17, 14, 14, 15, 15, 15, 16, 15, 19, 17, 16, 14, 15, 15, 14, 16, 17, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 617 280 [16, 15, 14, 14, 19, 15, 16, 16, 18, 19, 15, 16, 16, 15, 16, 14, 15, 14, 16, 15, 18, 15, 14, 15, 17, 14, 14, 15, 15, 14, 16, 15, 16, 16, 16, 15, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 617 320 [16, 16, 17, 14, 15, 16, 14, 14, 15, 15, 15, 15, 18, 15, 14, 18, 17, 15, 14, 16, 15, 16, 16, 15, 17, 16, 15, 15, 14, 15, 18, 17, 19, 17, 18, 17, 15, 18, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 379
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 617 360 [16, 16, 15, 18, 18, 17, 15, 15, 16, 15, 15, 18, 17, 16, 15, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 379 * 379 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 618
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 618 0 [17, 15, 16, 17, 15, 15, 16, 16, 15, 18, 14, 18, 22, 17, 15, 16, 15, 14, 17, 15, 15, 17, 15, 14, 16, 17, 15, 15, 17, 14, 15, 18, 16, 14, 14, 15, 16, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 618 40 [16, 17, 16, 14, 17, 15, 18, 14, 16, 17, 16, 16, 16, 15, 14, 15, 15, 17, 15, 17, 16, 16, 14, 17, 15, 16, 16, 18, 16, 16, 16, 16, 19, 16, 16, 19, 14, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 618 80 [15, 15, 17, 15, 15, 14, 15, 16, 15, 14, 16, 17, 15, 14, 17, 15, 16, 16, 17, 16, 16, 16, 15, 18, 15, 17, 17, 14, 16, 15, 17, 16, 15, 15, 14, 18, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 618 120 [17, 16, 15, 16, 17, 18, 16, 16, 15, 14, 14, 16, 15, 15, 15, 15, 14, 15, 17, 15, 15, 15, 15, 15, 16, 17, 15, 17, 15, 15, 15, 15, 15, 17, 16, 16, 18, 16, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 618 160 [15, 14, 16, 17, 14, 16, 17, 15, 15, 18, 16, 17, 15, 18, 15, 15, 15, 16, 16, 16, 16, 17, 16, 16, 18, 18, 15, 18, 14, 17, 15, 14, 17, 14, 17, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 618 200 [15, 19, 17, 16, 14, 15, 15, 17, 17, 14, 16, 17, 14, 15, 14, 17, 16, 15, 15, 16, 15, 15, 16, 16, 14, 17, 15, 15, 16, 17, 16, 16, 18, 16, 14, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 618 240 [15, 16, 18, 18, 15, 17, 16, 15, 18, 16, 16, 14, 15, 17, 14, 17, 15, 18, 14, 14, 15, 15, 16, 18, 15, 17, 14, 15, 14, 16, 16, 15, 17, 14, 16, 14, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 618 280 [18, 17, 15, 14, 17, 16, 17, 16, 16, 16, 16, 15, 15, 15, 16, 15, 16, 15, 17, 18, 19, 18, 16, 17, 16, 15, 16, 16, 16, 17, 17, 17, 16, 16, 17, 16, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 618 320 [14, 18, 14, 14, 14, 18, 16, 15, 16, 17, 16, 15, 16, 16, 19, 14, 15, 16, 16, 15, 15, 17, 15, 14, 16, 15, 16, 15, 16, 15, 15, 14, 17, 18, 16, 16, 16, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 378
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 618 360 [17, 17, 21, 16, 16, 16, 15, 16, 16, 16, 16, 17, 17, 15, 16, 19, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 378 * 378 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 619
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 619 0 [20, 15, 16, 16, 14, 16, 14, 16, 17, 15, 16, 14, 16, 19, 18, 17, 14, 17, 15, 17, 16, 16, 15, 16, 14, 16, 14, 17, 15, 16, 15, 15, 14, 16, 15, 14, 16, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 619 40 [16, 16, 16, 17, 15, 15, 18, 17, 17, 17, 16, 17, 17, 15, 19, 17, 17, 15, 15, 17, 16, 16, 16, 15, 15, 16, 19, 15, 19, 17, 17, 16, 14, 14, 15, 16, 17, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 619 80 [14, 18, 14, 16, 15, 15, 16, 16, 14, 16, 19, 17, 18, 18, 16, 17, 16, 16, 17, 16, 16, 16, 18, 16, 13, 16, 15, 17, 17, 15, 15, 15, 18, 17, 17, 15, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 619 120 [17, 15, 17, 15, 18, 17, 17, 16, 16, 16, 16, 17, 16, 15, 15, 14, 19, 17, 15, 16, 15, 16, 20, 15, 14, 15, 17, 17, 15, 15, 14, 16, 14, 15, 15, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 619 160 [16, 15, 15, 18, 15, 17, 15, 14, 15, 14, 17, 16, 15, 16, 15, 16, 15, 18, 17, 14, 15, 19, 16, 16, 17, 16, 14, 15, 16, 18, 16, 17, 16, 16, 15, 17, 15, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 619 200 [16, 16, 15, 16, 15, 16, 16, 15, 15, 16, 21, 14, 16, 15, 14, 16, 14, 19, 16, 17, 20, 16, 17, 16, 15, 18, 16, 16, 15, 15, 20, 16, 15, 16, 16, 15, 16, 15, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 619 240 [15, 14, 16, 15, 17, 20, 21, 15, 16, 18, 15, 15, 17, 18, 16, 15, 16, 17, 17, 16, 16, 15, 14, 16, 17, 14, 16, 15, 16, 15, 17, 17, 17, 19, 14, 15, 16, 18, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 619 280 [17, 16, 18, 15, 15, 17, 14, 15, 16, 16, 16, 15, 17, 18, 15, 19, 15, 17, 15, 16, 17, 15, 15, 16, 16, 15, 15, 18, 14, 18, 19, 15, 16, 18, 16, 15, 16, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 619 320 [17, 15, 16, 14, 17, 16, 16, 15, 15, 16, 18, 15, 14, 16, 19, 14, 15, 26, 16, 14, 16, 15, 18, 15, 14, 16, 16, 19, 17, 14, 14, 15, 16, 17, 14, 15, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 376
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 619 360 [16, 16, 14, 14, 17, 16, 16, 14, 17, 15, 14, 16, 15, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 376 * 376 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 620
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 620 0 [18, 17, 16, 17, 15, 16, 15, 14, 15, 17, 17, 18, 15, 16, 15, 15, 16, 15, 16, 16, 16, 16, 16, 16, 17, 18, 18, 15, 14, 14, 19, 16, 15, 19, 16, 17, 15, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 620 40 [16, 15, 16, 17, 16, 15, 16, 15, 15, 15, 17, 15, 19, 14, 17, 16, 15, 16, 15, 15, 16, 15, 15, 17, 16, 16, 14, 16, 16, 18, 16, 17, 15, 17, 19, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 620 80 [17, 14, 18, 14, 15, 18, 15, 17, 15, 16, 16, 16, 16, 15, 17, 15, 15, 17, 16, 16, 16, 16, 14, 17, 15, 17, 15, 16, 15, 16, 17, 17, 15, 16, 16, 18, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 620 120 [17, 16, 14, 18, 15, 17, 14, 15, 18, 16, 15, 15, 16, 20, 15, 17, 17, 16, 15, 16, 16, 16, 16, 16, 16, 16, 16, 15, 18, 16, 15, 15, 16, 16, 17, 17, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 620 160 [15, 15, 15, 15, 17, 16, 16, 16, 16, 15, 18, 16, 14, 15, 16, 14, 16, 17, 15, 14, 16, 19, 17, 15, 15, 16, 17, 15, 15, 17, 16, 14, 20, 16, 16, 14, 15, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 620 200 [16, 16, 15, 16, 16, 16, 15, 19, 17, 16, 15, 16, 16, 15, 17, 14, 14, 15, 17, 16, 15, 16, 22, 16, 15, 15, 15, 15, 17, 17, 18, 16, 18, 17, 15, 16, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 620 240 [16, 17, 15, 16, 16, 15, 16, 16, 14, 15, 19, 15, 15, 15, 14, 17, 14, 16, 14, 18, 16, 15, 16, 15, 15, 18, 15, 15, 16, 16, 17, 16, 14, 16, 15, 17, 15, 16, 18, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 620 280 [17, 17, 16, 18, 16, 15, 16, 14, 17, 16, 16, 17, 16, 15, 18, 15, 21, 16, 15, 16, 17, 13, 19, 15, 17, 16, 15, 16, 15, 19, 15, 16, 14, 15, 16, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 620 320 [15, 17, 16, 17, 16, 16, 17, 18, 15, 18, 16, 18, 15, 16, 15, 15, 16, 15, 15, 16, 16, 16, 15, 15, 15, 17, 16, 17, 16, 17, 17, 16, 15, 15, 14, 16, 16, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 375
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 620 360 [17, 17, 17, 17, 15, 15, 16, 18, 15, 21, 14, 14, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 375 * 375 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 621
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 621 0 [21, 18, 16, 15, 17, 15, 15, 18, 17, 16, 15, 16, 15, 19, 17, 14, 16, 15, 16, 16, 16, 18, 15, 15, 17, 15, 17, 16, 16, 18, 17, 15, 16, 15, 16, 16, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 621 40 [16, 14, 16, 15, 14, 16, 15, 17, 14, 16, 15, 17, 14, 15, 15, 14, 17, 15, 16, 15, 16, 18, 18, 15, 15, 15, 15, 15, 15, 17, 17, 17, 15, 15, 16, 17, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 621 80 [17, 19, 16, 16, 14, 17, 17, 15, 16, 14, 16, 15, 20, 17, 15, 17, 18, 15, 19, 16, 16, 15, 16, 15, 14, 16, 15, 15, 16, 15, 17, 15, 15, 15, 15, 15, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 621 120 [14, 15, 16, 17, 17, 15, 16, 15, 14, 14, 17, 14, 17, 18, 17, 15, 16, 15, 17, 16, 14, 17, 16, 15, 16, 16, 16, 14, 15, 14, 16, 18, 16, 17, 17, 17, 15, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 621 160 [16, 15, 15, 17, 14, 16, 16, 18, 15, 16, 16, 16, 15, 17, 18, 17, 14, 16, 15, 17, 14, 14, 15, 15, 14, 16, 15, 15, 14, 14, 15, 16, 15, 15, 15, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 621 200 [15, 15, 16, 15, 17, 17, 15, 15, 17, 15, 16, 17, 16, 16, 16, 17, 17, 15, 15, 16, 16, 16, 17, 15, 16, 15, 15, 15, 15, 15, 15, 15, 14, 14, 17, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 621 240 [15, 16, 16, 15, 16, 15, 16, 15, 14, 15, 16, 14, 15, 18, 15, 17, 17, 16, 17, 17, 16, 19, 13, 15, 19, 17, 17, 16, 19, 17, 16, 16, 15, 18, 18, 17, 18, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 621 280 [16, 19, 15, 16, 15, 17, 16, 14, 15, 15, 16, 18, 15, 15, 16, 16, 15, 15, 16, 13, 16, 15, 16, 16, 17, 16, 15, 15, 16, 17, 16, 14, 16, 14, 15, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 621 320 [17, 15, 15, 15, 17, 15, 15, 16, 15, 17, 15, 16, 17, 19, 15, 17, 17, 16, 15, 16, 15, 16, 15, 15, 18, 15, 15, 18, 16, 15, 17, 16, 17, 16, 16, 17, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 373
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 621 360 [14, 14, 16, 16, 15, 16, 17, 15, 16, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 373 * 373 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 622
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 622 0 [21, 17, 15, 16, 16, 16, 16, 16, 15, 16, 14, 16, 16, 17, 15, 15, 15, 15, 18, 17, 16, 15, 16, 16, 16, 16, 15, 16, 18, 15, 17, 15, 15, 16, 16, 15, 15, 14, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 622 40 [15, 17, 16, 20, 14, 16, 15, 14, 17, 15, 16, 15, 15, 16, 16, 15, 15, 16, 15, 15, 17, 15, 17, 15, 18, 15, 17, 16, 16, 17, 15, 15, 16, 16, 16, 15, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 622 80 [16, 18, 15, 17, 16, 17, 16, 15, 16, 15, 15, 15, 17, 16, 15, 16, 16, 15, 16, 19, 15, 16, 18, 16, 17, 17, 16, 16, 15, 16, 15, 15, 16, 15, 16, 16, 15, 15, 21, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 622 120 [21, 15, 14, 15, 16, 14, 17, 19, 15, 14, 16, 15, 15, 17, 15, 19, 15, 16, 15, 16, 16, 16, 16, 16, 16, 16, 15, 15, 16, 17, 19, 17, 16, 17, 14, 15, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 622 160 [15, 15, 16, 15, 17, 15, 16, 16, 16, 17, 19, 15, 15, 15, 15, 19, 16, 15, 16, 17, 15, 14, 19, 17, 16, 14, 18, 18, 15, 15, 16, 16, 14, 14, 15, 17, 18, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 622 200 [14, 16, 16, 16, 17, 15, 17, 15, 15, 15, 16, 16, 15, 16, 17, 15, 16, 15, 15, 17, 17, 16, 18, 15, 17, 17, 15, 16, 15, 17, 16, 15, 20, 19, 15, 15, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 622 240 [15, 14, 15, 18, 14, 15, 14, 16, 15, 15, 14, 17, 15, 20, 17, 16, 14, 17, 15, 15, 15, 14, 17, 16, 15, 17, 16, 15, 15, 18, 15, 14, 16, 14, 17, 16, 14, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 622 280 [18, 18, 16, 17, 15, 16, 17, 16, 15, 17, 17, 17, 19, 16, 15, 16, 14, 15, 17, 15, 19, 15, 16, 18, 16, 14, 15, 15, 15, 16, 15, 14, 16, 16, 15, 17, 18, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 622 320 [15, 16, 16, 15, 16, 18, 16, 14, 15, 17, 17, 16, 15, 16, 15, 15, 17, 15, 16, 15, 15, 15, 17, 15, 15, 15, 15, 17, 16, 17, 16, 19, 16, 17, 17, 18, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 371
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 622 360 [15, 16, 18, 16, 17, 18, 16, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 371 * 371 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 623
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 623 0 [21, 16, 17, 18, 16, 16, 16, 19, 15, 16, 15, 16, 17, 16, 14, 16, 15, 17, 14, 20, 17, 17, 16, 16, 14, 15, 16, 16, 16, 14, 15, 16, 17, 15, 18, 15, 17, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 623 40 [14, 16, 16, 15, 18, 16, 16, 16, 17, 15, 16, 15, 16, 17, 17, 15, 14, 16, 16, 15, 17, 16, 18, 15, 20, 16, 14, 17, 16, 18, 16, 17, 16, 16, 18, 14, 18, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 623 80 [16, 15, 14, 16, 15, 13, 15, 17, 16, 15, 15, 16, 15, 15, 15, 15, 16, 15, 18, 14, 15, 16, 14, 16, 17, 17, 16, 16, 14, 15, 17, 19, 16, 15, 17, 17, 16, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 623 120 [18, 18, 16, 16, 17, 16, 16, 16, 18, 16, 16, 16, 17, 15, 16, 15, 17, 16, 16, 15, 17, 17, 15, 14, 16, 15, 15, 18, 14, 16, 17, 15, 17, 18, 17, 14, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 623 160 [16, 15, 15, 16, 17, 15, 17, 16, 15, 14, 16, 16, 16, 18, 16, 15, 16, 15, 17, 16, 16, 16, 17, 17, 15, 17, 15, 16, 15, 15, 17, 15, 17, 17, 15, 17, 14, 15, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 623 200 [15, 16, 15, 15, 15, 16, 14, 15, 15, 18, 16, 14, 14, 15, 15, 18, 23, 17, 16, 15, 17, 14, 17, 17, 15, 16, 15, 14, 15, 21, 14, 17, 15, 15, 16, 17, 16, 19, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 623 240 [15, 15, 14, 16, 17, 19, 16, 16, 17, 16, 16, 18, 16, 17, 20, 16, 16, 18, 14, 15, 17, 15, 19, 18, 15, 16, 17, 18, 16, 16, 15, 16, 16, 15, 18, 15, 15, 16, 17, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 623 280 [16, 18, 17, 17, 19, 15, 17, 15, 17, 14, 16, 14, 15, 16, 16, 19, 15, 17, 15, 16, 14, 16, 15, 16, 15, 18, 17, 14, 15, 18, 15, 16, 17, 18, 17, 18, 15, 17, 22, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 623 320 [15, 16, 15, 15, 16, 15, 14, 15, 16, 14, 16, 16, 15, 15, 14, 15, 16, 18, 16, 16, 14, 17, 15, 18, 15, 15, 17, 15, 16, 15, 15, 18, 16, 14, 18, 15, 15, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 369
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 623 360 [16, 14, 17, 16, 19, 14, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 369 * 369 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 624
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 624 0 [16, 16, 15, 15, 17, 17, 15, 18, 16, 16, 16, 16, 15, 17, 16, 16, 15, 16, 16, 18, 16, 14, 15, 15, 18, 17, 17, 16, 14, 15, 16, 16, 16, 15, 15, 15, 15, 15, 17, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 624 40 [15, 16, 15, 17, 17, 16, 15, 21, 16, 15, 19, 17, 16, 16, 16, 15, 17, 17, 15, 15, 16, 14, 16, 17, 15, 19, 15, 17, 16, 16, 15, 14, 16, 14, 14, 19, 16, 14, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 624 80 [17, 17, 15, 15, 15, 17, 17, 16, 15, 15, 16, 15, 16, 16, 15, 14, 15, 14, 15, 15, 13, 18, 16, 16, 14, 15, 17, 18, 16, 14, 15, 16, 16, 18, 16, 16, 16, 19, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 624 120 [17, 15, 16, 15, 16, 14, 17, 15, 16, 17, 14, 16, 14, 17, 15, 18, 15, 15, 16, 16, 15, 15, 16, 14, 16, 15, 16, 16, 16, 14, 14, 16, 14, 17, 17, 15, 17, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 624 160 [16, 17, 15, 16, 15, 22, 16, 17, 16, 19, 14, 15, 17, 18, 21, 16, 17, 17, 16, 17, 15, 15, 14, 16, 18, 16, 15, 18, 16, 16, 16, 17, 17, 16, 16, 15, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 624 200 [15, 16, 16, 16, 16, 15, 15, 18, 17, 17, 15, 15, 17, 16, 15, 15, 15, 15, 17, 13, 14, 16, 14, 15, 16, 15, 16, 14, 18, 17, 16, 15, 15, 18, 16, 15, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 624 240 [17, 16, 15, 17, 16, 18, 15, 15, 16, 14, 16, 15, 18, 15, 19, 15, 15, 16, 16, 17, 18, 17, 14, 16, 15, 16, 16, 16, 15, 16, 19, 15, 16, 16, 16, 14, 14, 19, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 624 280 [15, 16, 14, 14, 17, 16, 15, 19, 16, 15, 15, 17, 13, 15, 15, 15, 14, 15, 16, 17, 14, 16, 18, 16, 17, 16, 16, 16, 16, 16, 14, 15, 20, 16, 17, 15, 16, 17, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 624 320 [17, 14, 15, 15, 15, 16, 15, 14, 15, 14, 17, 17, 18, 16, 16, 15, 15, 17, 15, 15, 18, 15, 14, 15, 17, 15, 15, 16, 15, 15, 15, 16, 18, 15, 15, 16, 17, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 368
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 624 360 [15, 15, 16, 16, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 368 * 368 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 625
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 625 0 [17, 15, 14, 15, 16, 16, 16, 15, 15, 16, 16, 17, 17, 15, 16, 17, 17, 15, 15, 16, 15, 15, 18, 14, 18, 15, 17, 14, 19, 16, 17, 17, 15, 17, 15, 19, 15, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 625 40 [15, 16, 18, 16, 14, 16, 18, 17, 15, 16, 15, 16, 18, 15, 16, 13, 15, 16, 18, 16, 15, 16, 16, 13, 17, 17, 17, 18, 16, 16, 19, 18, 15, 18, 16, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 625 80 [16, 15, 15, 17, 16, 18, 15, 16, 14, 15, 17, 14, 16, 22, 16, 15, 14, 16, 14, 15, 15, 16, 16, 14, 15, 15, 15, 16, 16, 17, 16, 15, 16, 16, 16, 17, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 625 120 [14, 16, 18, 17, 14, 17, 17, 16, 18, 15, 15, 15, 18, 16, 15, 18, 17, 17, 17, 14, 17, 19, 16, 14, 18, 15, 17, 20, 15, 17, 15, 14, 16, 15, 16, 20, 15, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 625 160 [15, 17, 15, 18, 16, 18, 15, 14, 16, 17, 15, 15, 15, 16, 19, 15, 16, 15, 16, 15, 16, 14, 15, 17, 16, 15, 17, 17, 19, 17, 15, 16, 16, 16, 15, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 625 200 [16, 16, 15, 15, 16, 14, 15, 17, 14, 15, 17, 16, 16, 15, 16, 16, 15, 18, 16, 15, 14, 16, 16, 15, 17, 15, 18, 16, 15, 16, 17, 16, 17, 16, 15, 16, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 625 240 [16, 16, 16, 14, 16, 15, 16, 17, 17, 16, 14, 17, 14, 16, 15, 16, 17, 16, 17, 18, 14, 17, 16, 16, 17, 15, 15, 17, 14, 16, 16, 14, 18, 16, 18, 17, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 625 280 [17, 14, 15, 15, 15, 17, 14, 15, 15, 16, 16, 15, 16, 15, 16, 17, 15, 16, 16, 15, 17, 16, 17, 14, 14, 15, 14, 15, 16, 16, 17, 19, 15, 15, 15, 15, 17, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 625 320 [19, 15, 15, 16, 14, 15, 18, 15, 16, 14, 16, 16, 16, 16, 20, 18, 16, 14, 17, 15, 15, 16, 16, 14, 17, 16, 15, 15, 16, 15, 16, 15, 15, 15, 16, 14, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 366
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 625 360 [14, 15, 16, 18, 13, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 366 * 366 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 626
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 626 0 [18, 14, 17, 14, 15, 15, 16, 16, 15, 14, 16, 15, 16, 16, 16, 16, 15, 14, 15, 19, 17, 15, 17, 16, 18, 17, 16, 14, 15, 16, 19, 15, 16, 15, 14, 14, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 626 40 [18, 15, 16, 17, 17, 16, 15, 16, 17, 15, 16, 15, 14, 15, 17, 16, 15, 16, 14, 15, 15, 14, 14, 16, 15, 14, 17, 15, 17, 15, 14, 15, 15, 16, 20, 14, 17, 18, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 626 80 [18, 16, 17, 15, 16, 15, 16, 17, 14, 16, 18, 15, 16, 19, 15, 15, 16, 17, 17, 16, 16, 16, 15, 17, 15, 15, 18, 14, 15, 16, 15, 18, 16, 17, 15, 16, 17, 17, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 626 120 [16, 16, 15, 15, 16, 15, 15, 15, 17, 18, 15, 18, 17, 15, 18, 16, 16, 14, 15, 14, 16, 16, 16, 17, 16, 14, 16, 20, 15, 19, 15, 15, 16, 15, 16, 16, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 626 160 [15, 16, 14, 17, 16, 16, 15, 15, 15, 15, 16, 15, 16, 16, 17, 17, 16, 15, 16, 17, 14, 15, 15, 14, 15, 15, 15, 15, 14, 15, 15, 16, 16, 18, 14, 14, 18, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 626 200 [18, 15, 14, 15, 15, 16, 16, 18, 18, 15, 16, 16, 15, 14, 16, 17, 15, 15, 15, 16, 18, 16, 18, 16, 15, 15, 15, 15, 18, 17, 16, 15, 14, 17, 17, 15, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 626 240 [18, 18, 15, 15, 14, 14, 15, 14, 17, 15, 16, 16, 16, 14, 16, 16, 15, 15, 15, 19, 17, 15, 17, 16, 18, 16, 17, 16, 18, 16, 15, 15, 15, 15, 15, 16, 16, 20, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 626 280 [17, 16, 15, 15, 15, 15, 15, 19, 16, 17, 14, 15, 14, 14, 15, 15, 16, 17, 15, 16, 15, 15, 17, 15, 15, 18, 17, 15, 15, 16, 15, 16, 17, 16, 14, 17, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 626 320 [17, 16, 17, 17, 16, 16, 17, 17, 14, 16, 16, 15, 14, 15, 15, 16, 14, 15, 15, 15, 15, 15, 18, 15, 17, 17, 18, 15, 16, 16, 17, 14, 15, 14, 15, 15, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 364
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 626 360 [16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 364 * 364 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
