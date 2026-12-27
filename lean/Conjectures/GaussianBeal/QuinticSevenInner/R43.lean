import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL43 : List Nat := [627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 638]

set_option maxHeartbeats 0 in
theorem rowsOK43 : ∀ t ∈ rowsL43, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 627
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 627 0 [15, 15, 18, 14, 15, 14, 15, 15, 16, 18, 15, 14, 14, 17, 15, 15, 18, 18, 18, 17, 15, 18, 20, 15, 15, 20, 17, 17, 15, 15, 16, 16, 16, 17, 17, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 627 40 [16, 13, 19, 15, 18, 15, 15, 18, 15, 17, 14, 15, 15, 15, 14, 16, 15, 16, 14, 18, 14, 16, 19, 14, 16, 14, 16, 15, 17, 13, 15, 16, 15, 15, 16, 16, 15, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 627 80 [17, 16, 14, 15, 15, 17, 17, 18, 17, 19, 16, 14, 17, 17, 16, 17, 16, 17, 15, 14, 15, 16, 15, 16, 16, 19, 14, 16, 16, 16, 17, 14, 16, 16, 15, 17, 15, 18, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 627 120 [16, 16, 15, 14, 18, 15, 15, 15, 16, 15, 14, 14, 15, 16, 20, 14, 15, 16, 15, 16, 16, 16, 13, 17, 17, 16, 15, 16, 15, 17, 16, 16, 14, 16, 16, 18, 17, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 627 160 [16, 15, 15, 15, 17, 18, 16, 16, 15, 14, 16, 15, 16, 14, 17, 14, 15, 14, 16, 17, 14, 16, 15, 15, 15, 15, 14, 17, 15, 17, 15, 15, 16, 15, 15, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 627 200 [15, 16, 17, 17, 15, 15, 16, 15, 20, 17, 16, 16, 19, 15, 15, 15, 17, 16, 16, 14, 18, 15, 16, 17, 14, 15, 17, 15, 15, 15, 16, 19, 17, 17, 16, 16, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 627 240 [18, 14, 16, 16, 13, 14, 15, 14, 15, 16, 17, 16, 14, 17, 17, 19, 16, 15, 17, 15, 14, 15, 15, 15, 16, 17, 15, 15, 15, 17, 18, 16, 16, 16, 15, 16, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 627 280 [17, 15, 16, 15, 18, 16, 17, 16, 15, 16, 15, 15, 16, 15, 14, 16, 18, 14, 17, 15, 20, 16, 15, 15, 18, 16, 16, 15, 15, 20, 16, 16, 17, 15, 16, 15, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 627 320 [16, 15, 14, 16, 17, 15, 16, 14, 16, 17, 18, 17, 15, 17, 16, 16, 17, 17, 15, 15, 18, 17, 14, 15, 15, 17, 17, 19, 19, 19, 17, 15, 17, 15, 19, 14, 16, 21, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 363
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 627 360 [16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 363 * 363 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 628
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 628 0 [18, 18, 14, 16, 16, 16, 17, 15, 15, 14, 15, 15, 17, 16, 16, 17, 17, 16, 18, 17, 14, 17, 14, 14, 16, 17, 16, 16, 17, 16, 16, 14, 16, 16, 15, 16, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 628 40 [16, 15, 15, 15, 15, 17, 18, 15, 16, 18, 14, 17, 14, 19, 14, 16, 16, 14, 17, 16, 16, 17, 15, 16, 15, 15, 14, 16, 14, 15, 15, 16, 15, 15, 14, 14, 18, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 628 80 [15, 14, 18, 15, 16, 16, 15, 16, 16, 15, 17, 16, 15, 16, 16, 14, 16, 15, 16, 15, 16, 16, 20, 15, 18, 15, 18, 16, 16, 17, 15, 17, 15, 15, 20, 16, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 628 120 [16, 16, 16, 16, 15, 15, 15, 15, 18, 16, 15, 16, 16, 15, 15, 19, 15, 16, 16, 15, 15, 14, 16, 18, 15, 16, 15, 19, 14, 17, 17, 15, 15, 16, 16, 16, 19, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 628 160 [15, 16, 17, 14, 15, 15, 16, 16, 16, 16, 15, 16, 17, 16, 16, 14, 17, 17, 15, 15, 17, 16, 15, 16, 15, 16, 16, 15, 15, 16, 17, 16, 15, 16, 15, 16, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 628 200 [16, 15, 15, 15, 14, 16, 16, 15, 14, 14, 15, 17, 15, 14, 16, 15, 16, 17, 14, 16, 16, 14, 17, 16, 16, 14, 16, 15, 18, 16, 17, 16, 14, 14, 15, 15, 15, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 628 240 [16, 15, 15, 18, 17, 16, 15, 17, 16, 17, 16, 14, 16, 14, 15, 15, 19, 15, 15, 16, 16, 15, 16, 16, 17, 17, 14, 15, 18, 16, 15, 17, 18, 16, 15, 14, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 628 280 [15, 15, 16, 16, 17, 15, 15, 15, 16, 15, 16, 15, 17, 16, 14, 16, 15, 14, 15, 16, 15, 15, 17, 15, 15, 18, 14, 14, 21, 19, 14, 17, 16, 15, 15, 17, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 628 320 [16, 15, 15, 15, 15, 17, 15, 16, 17, 16, 15, 15, 16, 16, 16, 16, 15, 15, 15, 16, 14, 17, 16, 15, 15, 16, 15, 17, 16, 17, 16, 17, 16, 17, 15, 15, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 361
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 628 360 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 361 * 361 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 629
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 629 0 [16, 17, 15, 16, 16, 15, 18, 15, 15, 14, 16, 18, 17, 19, 18, 15, 14, 16, 16, 15, 17, 17, 16, 17, 16, 17, 17, 14, 16, 15, 16, 14, 16, 15, 14, 17, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 629 40 [16, 14, 14, 16, 19, 16, 18, 16, 16, 15, 17, 15, 15, 15, 17, 15, 19, 16, 17, 15, 17, 15, 15, 15, 19, 17, 17, 15, 17, 16, 15, 17, 17, 17, 16, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 629 80 [14, 15, 17, 15, 16, 16, 16, 16, 15, 15, 15, 14, 16, 16, 14, 15, 15, 15, 16, 17, 17, 19, 16, 14, 14, 17, 14, 15, 17, 16, 16, 17, 17, 15, 19, 17, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 629 120 [18, 16, 14, 16, 15, 20, 15, 17, 17, 15, 17, 14, 17, 17, 15, 15, 17, 15, 14, 16, 15, 14, 17, 16, 17, 17, 15, 18, 17, 19, 14, 14, 15, 15, 15, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 629 160 [17, 15, 19, 17, 14, 15, 16, 15, 16, 15, 15, 18, 15, 14, 16, 18, 17, 15, 15, 17, 15, 16, 15, 18, 16, 16, 17, 18, 16, 17, 17, 16, 15, 15, 16, 16, 15, 16, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 629 200 [17, 15, 13, 14, 14, 18, 16, 15, 14, 16, 16, 16, 14, 15, 14, 15, 15, 15, 16, 15, 15, 17, 15, 16, 16, 14, 15, 17, 18, 14, 15, 17, 16, 16, 15, 16, 17, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 629 240 [16, 17, 16, 15, 14, 19, 16, 15, 17, 16, 16, 16, 15, 15, 14, 16, 15, 16, 15, 17, 14, 15, 18, 15, 17, 15, 15, 15, 17, 16, 16, 15, 15, 16, 15, 15, 17, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 629 280 [15, 16, 14, 16, 15, 17, 15, 16, 16, 15, 15, 16, 17, 21, 15, 17, 17, 16, 15, 17, 16, 16, 16, 16, 17, 16, 16, 15, 18, 15, 15, 15, 15, 16, 15, 15, 15, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 359
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 629 320 [14, 14, 15, 15, 14, 17, 16, 15, 15, 16, 16, 16, 20, 16, 18, 15, 15, 15, 14, 16, 16, 16, 15, 16, 17, 15, 15, 15, 15, 17, 16, 15, 15, 15, 16, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 359 * 359 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 630
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 630 0 [19, 18, 15, 14, 17, 16, 17, 16, 16, 17, 15, 17, 16, 16, 16, 16, 15, 15, 17, 16, 16, 17, 14, 15, 15, 16, 16, 17, 16, 15, 15, 16, 15, 15, 16, 14, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 630 40 [14, 14, 15, 18, 14, 16, 16, 15, 17, 15, 17, 15, 22, 15, 15, 17, 16, 15, 17, 14, 17, 14, 18, 15, 16, 15, 15, 18, 15, 16, 15, 16, 14, 15, 15, 16, 16, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 630 80 [15, 14, 14, 17, 15, 15, 16, 14, 16, 16, 15, 13, 16, 14, 14, 20, 15, 14, 16, 15, 16, 16, 15, 16, 16, 17, 18, 16, 16, 16, 18, 16, 15, 17, 15, 18, 16, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 630 120 [15, 17, 15, 16, 16, 15, 16, 15, 17, 16, 13, 16, 16, 16, 16, 16, 16, 16, 17, 14, 14, 16, 14, 15, 18, 16, 16, 15, 15, 14, 16, 16, 14, 15, 18, 16, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 630 160 [16, 18, 16, 15, 16, 14, 14, 17, 20, 15, 19, 15, 16, 17, 16, 16, 18, 18, 15, 16, 16, 14, 17, 16, 16, 16, 15, 15, 18, 16, 16, 15, 16, 18, 15, 17, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 630 200 [15, 16, 16, 14, 15, 17, 15, 16, 15, 17, 16, 16, 15, 14, 17, 15, 18, 17, 16, 15, 16, 16, 17, 15, 16, 16, 15, 14, 15, 16, 14, 14, 15, 15, 14, 16, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 630 240 [17, 16, 15, 17, 15, 19, 17, 15, 16, 17, 17, 19, 17, 17, 19, 20, 16, 14, 15, 17, 18, 15, 17, 18, 16, 17, 17, 16, 16, 17, 17, 15, 19, 15, 13, 15, 15, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 630 280 [16, 16, 18, 16, 17, 15, 15, 17, 16, 15, 16, 17, 15, 16, 15, 17, 15, 16, 15, 16, 15, 16, 17, 16, 16, 16, 16, 15, 16, 15, 14, 16, 18, 15, 15, 16, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 357
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 630 320 [15, 17, 16, 16, 17, 14, 14, 19, 16, 16, 15, 15, 17, 15, 15, 16, 15, 14, 16, 14, 17, 16, 17, 16, 19, 16, 15, 17, 14, 15, 15, 17, 15, 14, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 357 * 357 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 631
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 631 0 [21, 14, 17, 14, 15, 16, 13, 17, 16, 16, 15, 18, 15, 15, 15, 14, 15, 16, 17, 18, 15, 14, 15, 15, 16, 16, 15, 16, 17, 16, 17, 14, 17, 15, 16, 16, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 631 40 [14, 17, 17, 15, 16, 18, 15, 16, 17, 14, 17, 16, 16, 16, 15, 13, 16, 18, 16, 17, 17, 15, 15, 15, 15, 15, 15, 15, 16, 15, 15, 16, 14, 17, 18, 17, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 631 80 [15, 14, 16, 19, 16, 16, 16, 19, 17, 17, 15, 16, 15, 15, 16, 18, 15, 15, 18, 17, 15, 16, 16, 14, 17, 15, 17, 17, 15, 17, 17, 15, 15, 14, 16, 17, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 631 120 [18, 14, 19, 15, 15, 13, 16, 16, 13, 16, 15, 15, 19, 14, 15, 16, 16, 18, 18, 15, 16, 15, 15, 17, 16, 14, 15, 16, 16, 15, 16, 14, 14, 15, 17, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 631 160 [18, 16, 15, 15, 16, 16, 17, 16, 17, 17, 15, 16, 16, 17, 14, 16, 15, 15, 14, 15, 15, 18, 17, 16, 15, 15, 17, 15, 16, 14, 16, 17, 15, 17, 15, 17, 17, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 631 200 [16, 16, 15, 14, 18, 16, 16, 16, 17, 16, 15, 15, 15, 19, 15, 15, 15, 16, 16, 18, 14, 15, 15, 15, 15, 16, 15, 15, 17, 16, 17, 16, 15, 15, 20, 14, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 631 240 [16, 13, 16, 16, 16, 16, 18, 16, 15, 19, 15, 14, 17, 15, 18, 15, 18, 16, 14, 16, 17, 15, 16, 18, 15, 16, 15, 16, 17, 15, 15, 17, 15, 15, 15, 16, 14, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 631 280 [18, 14, 16, 17, 17, 15, 18, 17, 17, 16, 16, 17, 15, 20, 15, 16, 16, 15, 15, 16, 15, 17, 15, 16, 15, 17, 17, 16, 14, 15, 15, 14, 15, 16, 16, 15, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 356
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 631 320 [15, 16, 16, 16, 17, 15, 15, 16, 16, 15, 17, 16, 17, 15, 16, 15, 14, 16, 14, 18, 16, 17, 15, 16, 15, 15, 14, 15, 14, 15, 16, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 356 * 356 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 632
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 632 0 [15, 17, 17, 16, 15, 15, 16, 15, 15, 15, 15, 16, 15, 18, 14, 15, 16, 16, 15, 15, 17, 15, 16, 15, 16, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 632 40 [16, 14, 16, 15, 17, 17, 14, 13, 15, 16, 16, 14, 15, 16, 16, 17, 16, 16, 16, 14, 16, 15, 16, 15, 15, 14, 16, 14, 15, 16, 17, 14, 17, 16, 17, 15, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 632 80 [21, 16, 16, 15, 15, 16, 14, 15, 17, 15, 16, 14, 18, 15, 18, 16, 18, 15, 14, 17, 15, 15, 15, 16, 14, 18, 16, 16, 15, 15, 14, 17, 15, 14, 15, 16, 15, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 632 120 [18, 17, 14, 15, 15, 14, 14, 16, 16, 16, 14, 15, 15, 18, 15, 15, 15, 17, 15, 14, 13, 16, 16, 15, 14, 16, 16, 16, 16, 15, 16, 15, 21, 15, 18, 15, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 632 160 [19, 14, 17, 15, 22, 14, 15, 19, 15, 18, 17, 14, 16, 15, 14, 14, 16, 16, 16, 14, 14, 15, 18, 15, 16, 15, 15, 17, 14, 14, 16, 14, 16, 14, 16, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 632 200 [17, 14, 16, 18, 16, 15, 16, 16, 17, 15, 20, 16, 18, 16, 17, 16, 15, 17, 16, 15, 17, 17, 15, 16, 17, 15, 16, 15, 18, 15, 15, 17, 16, 16, 17, 15, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 632 240 [15, 17, 14, 15, 16, 16, 15, 17, 16, 14, 20, 15, 15, 15, 14, 17, 17, 15, 17, 17, 15, 17, 15, 15, 15, 15, 15, 18, 16, 17, 15, 16, 15, 16, 15, 16, 19, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 632 280 [16, 15, 20, 15, 16, 16, 16, 14, 15, 15, 15, 15, 15, 15, 17, 15, 16, 15, 17, 16, 15, 16, 14, 14, 17, 17, 19, 20, 16, 15, 16, 15, 17, 14, 18, 16, 15, 14, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 354
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 632 320 [15, 18, 16, 17, 17, 20, 17, 15, 18, 15, 17, 15, 16, 17, 15, 15, 16, 16, 16, 16, 17, 17, 19, 16, 14, 16, 16, 17, 14, 15, 18, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 354 * 354 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 633
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 633 0 [19, 17, 16, 15, 17, 18, 17, 14, 17, 17, 17, 16, 15, 15, 17, 15, 16, 17, 18, 15, 16, 17, 17, 16, 15, 15, 14, 17, 14, 15, 17, 16, 15, 14, 16, 18, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 633 40 [19, 15, 16, 16, 15, 15, 15, 15, 14, 16, 16, 13, 17, 16, 14, 17, 16, 15, 13, 17, 15, 16, 18, 14, 17, 16, 16, 16, 15, 16, 16, 17, 17, 18, 15, 17, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 633 80 [15, 15, 17, 16, 15, 17, 14, 15, 17, 14, 15, 17, 18, 16, 18, 15, 14, 15, 14, 15, 17, 15, 15, 15, 16, 16, 15, 17, 15, 16, 17, 15, 14, 16, 16, 13, 16, 17, 18, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 633 120 [15, 14, 15, 15, 14, 17, 16, 14, 15, 17, 15, 18, 16, 18, 16, 15, 18, 15, 15, 14, 16, 16, 15, 16, 18, 17, 16, 15, 14, 15, 14, 19, 16, 15, 16, 15, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 633 160 [16, 17, 16, 15, 14, 16, 15, 16, 14, 16, 15, 16, 16, 16, 16, 20, 14, 16, 16, 18, 16, 16, 17, 15, 15, 14, 14, 17, 15, 18, 17, 15, 16, 13, 16, 16, 16, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 633 200 [15, 16, 15, 15, 15, 16, 18, 16, 16, 14, 16, 18, 17, 16, 16, 15, 14, 18, 16, 17, 17, 15, 16, 15, 16, 16, 17, 15, 16, 16, 17, 15, 16, 15, 16, 15, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 633 240 [15, 13, 15, 16, 18, 16, 16, 16, 16, 17, 18, 14, 15, 17, 15, 15, 17, 16, 17, 15, 16, 15, 15, 15, 16, 15, 16, 16, 17, 16, 15, 16, 15, 17, 15, 15, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 633 280 [16, 16, 16, 15, 15, 17, 14, 16, 16, 16, 14, 16, 15, 17, 18, 17, 16, 15, 17, 16, 18, 15, 15, 14, 16, 16, 17, 17, 15, 17, 16, 16, 14, 16, 15, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 352
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 633 320 [16, 15, 14, 16, 15, 17, 17, 16, 16, 16, 14, 16, 17, 15, 16, 15, 16, 18, 14, 18, 14, 16, 17, 18, 15, 17, 15, 15, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 352 * 352 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 634
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 634 0 [14, 15, 16, 16, 15, 16, 15, 16, 17, 17, 17, 16, 16, 15, 16, 14, 17, 15, 16, 18, 16, 18, 15, 16, 17, 15, 15, 15, 16, 15, 15, 16, 16, 18, 18, 16, 14, 15, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 634 40 [16, 16, 14, 15, 16, 16, 17, 16, 17, 15, 16, 16, 16, 17, 14, 15, 17, 18, 19, 16, 16, 15, 17, 17, 18, 14, 15, 15, 17, 17, 18, 15, 16, 15, 15, 15, 13, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 634 80 [17, 16, 15, 16, 15, 14, 14, 15, 13, 17, 18, 14, 14, 15, 15, 16, 17, 15, 15, 15, 15, 18, 15, 17, 17, 17, 19, 14, 15, 17, 16, 17, 15, 14, 17, 16, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 634 120 [16, 15, 15, 18, 16, 15, 15, 19, 17, 17, 15, 15, 15, 17, 14, 14, 17, 14, 15, 17, 14, 15, 17, 16, 14, 17, 17, 14, 22, 16, 18, 16, 15, 17, 19, 15, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 634 160 [17, 16, 13, 15, 15, 15, 16, 15, 15, 20, 14, 17, 18, 15, 15, 15, 18, 16, 16, 14, 16, 16, 15, 17, 16, 15, 16, 15, 17, 16, 19, 15, 20, 16, 17, 19, 15, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 634 200 [16, 16, 15, 15, 16, 16, 16, 16, 15, 16, 15, 17, 15, 15, 14, 16, 14, 17, 18, 15, 17, 15, 15, 15, 17, 16, 16, 16, 15, 16, 16, 17, 16, 16, 17, 16, 17, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 634 240 [14, 19, 16, 17, 15, 14, 18, 16, 14, 18, 18, 16, 15, 15, 16, 18, 14, 20, 14, 14, 16, 15, 17, 16, 15, 16, 17, 17, 14, 14, 16, 16, 16, 15, 20, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 634 280 [14, 14, 19, 14, 15, 16, 15, 15, 15, 16, 14, 15, 16, 15, 16, 15, 16, 16, 16, 16, 16, 16, 15, 16, 18, 15, 17, 18, 18, 15, 16, 16, 15, 14, 15, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 350
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 634 320 [16, 15, 15, 15, 16, 16, 15, 16, 16, 18, 13, 14, 14, 15, 17, 14, 15, 15, 14, 16, 16, 17, 15, 16, 15, 14, 15, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 350 * 350 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 635
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 635 0 [16, 18, 15, 15, 15, 17, 15, 16, 15, 18, 15, 17, 14, 15, 17, 15, 16, 18, 20, 16, 15, 16, 16, 15, 16, 15, 18, 15, 15, 15, 15, 15, 15, 18, 15, 17, 18, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 635 40 [15, 16, 15, 16, 15, 17, 15, 16, 15, 16, 15, 15, 16, 17, 16, 16, 16, 15, 16, 17, 20, 19, 17, 15, 17, 14, 22, 15, 16, 17, 16, 17, 14, 17, 16, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 635 80 [15, 15, 17, 16, 14, 14, 16, 16, 16, 17, 15, 16, 15, 16, 16, 17, 13, 18, 15, 19, 16, 18, 15, 16, 18, 17, 17, 16, 16, 15, 18, 14, 17, 17, 20, 16, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 635 120 [18, 18, 17, 18, 16, 16, 17, 16, 16, 17, 16, 15, 16, 14, 16, 17, 14, 15, 16, 15, 16, 14, 18, 16, 21, 15, 14, 15, 13, 16, 15, 21, 16, 18, 15, 15, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 635 160 [14, 17, 15, 15, 16, 16, 18, 16, 17, 15, 20, 16, 16, 16, 16, 16, 14, 16, 16, 14, 15, 15, 19, 16, 18, 16, 14, 16, 15, 15, 14, 15, 17, 18, 14, 16, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 635 200 [15, 16, 14, 15, 16, 16, 14, 16, 17, 14, 17, 17, 16, 15, 16, 19, 16, 15, 16, 15, 16, 17, 16, 17, 16, 15, 17, 16, 15, 14, 15, 18, 15, 14, 17, 16, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 635 240 [16, 15, 17, 16, 15, 21, 16, 15, 15, 16, 17, 15, 20, 16, 16, 14, 16, 15, 15, 18, 15, 17, 15, 14, 15, 18, 16, 14, 16, 17, 16, 14, 18, 16, 15, 16, 20, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 635 280 [16, 15, 15, 16, 16, 14, 15, 16, 16, 16, 16, 15, 17, 14, 15, 16, 16, 16, 17, 18, 16, 14, 17, 15, 15, 16, 16, 18, 16, 16, 16, 17, 14, 17, 18, 17, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 348
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 635 320 [16, 17, 16, 14, 16, 14, 15, 18, 17, 15, 15, 15, 15, 16, 14, 16, 19, 15, 15, 16, 17, 18, 17, 14, 17, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 348 * 348 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 636
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 636 0 [18, 16, 15, 13, 15, 16, 16, 17, 15, 16, 16, 15, 15, 15, 15, 17, 16, 17, 15, 19, 15, 19, 14, 18, 15, 15, 14, 15, 17, 15, 16, 14, 17, 19, 14, 13, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 636 40 [16, 16, 19, 17, 17, 15, 14, 15, 16, 18, 19, 15, 14, 16, 16, 18, 15, 16, 15, 15, 15, 16, 16, 15, 14, 16, 15, 17, 15, 19, 16, 17, 15, 17, 19, 17, 18, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 636 80 [15, 22, 16, 18, 14, 17, 14, 19, 18, 17, 18, 15, 15, 16, 16, 16, 13, 17, 17, 16, 15, 15, 16, 17, 15, 17, 15, 14, 14, 15, 20, 16, 15, 17, 17, 16, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 636 120 [17, 15, 15, 17, 16, 14, 15, 19, 16, 14, 14, 14, 17, 15, 17, 15, 15, 17, 14, 16, 17, 15, 16, 17, 17, 15, 15, 17, 13, 15, 18, 15, 15, 15, 15, 17, 16, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 636 160 [15, 17, 16, 16, 16, 17, 16, 16, 15, 15, 17, 15, 16, 17, 17, 15, 16, 17, 15, 17, 16, 16, 15, 15, 17, 18, 16, 16, 15, 17, 16, 15, 14, 17, 15, 15, 14, 17, 14, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 636 200 [17, 16, 17, 16, 16, 14, 15, 19, 17, 13, 16, 17, 16, 15, 16, 17, 17, 15, 15, 18, 16, 15, 16, 18, 17, 16, 15, 16, 16, 17, 16, 15, 16, 16, 16, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 636 240 [19, 15, 17, 16, 16, 15, 15, 16, 16, 16, 17, 15, 19, 16, 17, 16, 15, 15, 15, 17, 17, 16, 14, 17, 17, 16, 15, 16, 18, 15, 15, 17, 17, 15, 16, 15, 16, 18, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 636 280 [15, 16, 15, 16, 16, 15, 18, 14, 18, 15, 15, 16, 16, 16, 14, 16, 16, 16, 16, 18, 18, 18, 14, 16, 16, 17, 14, 18, 16, 18, 16, 17, 16, 16, 15, 17, 15, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 347
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 636 320 [15, 16, 17, 17, 16, 15, 16, 16, 15, 18, 15, 14, 16, 16, 17, 16, 19, 16, 16, 16, 14, 18, 15, 15, 17, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 347 * 347 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 637
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 637 0 [14, 15, 15, 15, 15, 16, 15, 16, 16, 14, 15, 16, 17, 15, 14, 17, 15, 17, 14, 17, 15, 16, 15, 17, 14, 17, 16, 16, 18, 15, 16, 15, 16, 15, 15, 15, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 637 40 [17, 15, 15, 14, 19, 16, 15, 14, 15, 14, 16, 18, 18, 15, 16, 14, 17, 14, 15, 16, 17, 16, 16, 15, 14, 14, 17, 16, 16, 15, 15, 16, 17, 14, 15, 15, 14, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 637 80 [17, 16, 16, 16, 19, 15, 15, 14, 17, 16, 16, 15, 16, 16, 16, 15, 17, 19, 14, 17, 15, 18, 15, 15, 15, 15, 15, 14, 15, 15, 18, 15, 17, 15, 17, 18, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 637 120 [16, 14, 15, 15, 15, 17, 16, 16, 15, 14, 15, 15, 15, 17, 15, 16, 15, 15, 14, 17, 15, 16, 19, 17, 17, 16, 18, 16, 17, 15, 16, 15, 16, 14, 18, 20, 14, 20, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 637 160 [15, 19, 17, 16, 16, 19, 17, 16, 16, 15, 16, 16, 14, 16, 17, 16, 15, 18, 17, 16, 14, 14, 14, 16, 15, 16, 15, 15, 16, 17, 16, 14, 15, 16, 15, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 637 200 [20, 19, 14, 16, 19, 17, 17, 16, 16, 15, 15, 15, 15, 15, 16, 17, 14, 16, 19, 14, 14, 17, 16, 17, 14, 14, 16, 17, 15, 18, 15, 16, 18, 16, 17, 15, 14, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 637 240 [16, 13, 14, 19, 17, 14, 16, 16, 14, 17, 15, 14, 14, 16, 18, 15, 17, 19, 14, 15, 15, 16, 14, 16, 20, 17, 16, 20, 15, 14, 15, 15, 17, 15, 15, 16, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 637 280 [16, 13, 16, 16, 17, 15, 14, 14, 16, 19, 15, 16, 15, 14, 16, 18, 15, 17, 14, 16, 19, 15, 15, 14, 16, 16, 17, 15, 16, 15, 15, 15, 15, 14, 14, 17, 15, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 345
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 637 320 [14, 14, 17, 15, 15, 16, 16, 17, 17, 15, 16, 15, 17, 18, 15, 15, 16, 16, 17, 17, 20, 14, 22, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 345 * 345 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 638
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 638 0 [16, 16, 14, 16, 14, 18, 16, 17, 15, 15, 16, 17, 16, 16, 16, 15, 15, 18, 17, 17, 16, 15, 18, 14, 16, 17, 17, 16, 21, 20, 16, 15, 16, 16, 17, 15, 18, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 638 40 [18, 15, 15, 16, 19, 16, 16, 16, 14, 16, 16, 16, 15, 17, 15, 16, 15, 15, 16, 17, 15, 16, 17, 15, 16, 14, 14, 16, 19, 16, 14, 15, 16, 17, 16, 15, 14, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 638 80 [16, 17, 15, 15, 16, 15, 15, 15, 16, 17, 16, 19, 18, 15, 16, 16, 16, 15, 15, 15, 15, 17, 16, 15, 15, 17, 17, 16, 15, 14, 17, 15, 16, 16, 15, 14, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 638 120 [17, 16, 18, 15, 15, 16, 14, 16, 15, 14, 15, 15, 17, 16, 17, 17, 16, 16, 18, 16, 19, 14, 16, 16, 15, 17, 15, 15, 16, 15, 18, 15, 15, 17, 17, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 638 160 [15, 16, 16, 15, 14, 16, 15, 17, 15, 16, 15, 19, 17, 14, 13, 14, 18, 18, 15, 15, 15, 14, 16, 15, 14, 15, 15, 15, 15, 17, 16, 15, 15, 14, 15, 16, 14, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 638 200 [15, 19, 14, 15, 16, 15, 14, 18, 15, 18, 16, 19, 15, 18, 17, 16, 18, 16, 19, 15, 16, 17, 17, 16, 15, 15, 19, 16, 20, 15, 15, 14, 17, 15, 15, 14, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 638 240 [16, 15, 14, 16, 18, 14, 15, 16, 15, 15, 17, 14, 18, 15, 15, 14, 16, 17, 17, 18, 16, 16, 17, 14, 16, 15, 16, 18, 15, 20, 17, 17, 18, 15, 17, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 638 280 [18, 15, 14, 17, 15, 18, 16, 16, 16, 15, 15, 17, 16, 16, 16, 15, 17, 17, 16, 19, 16, 15, 16, 14, 16, 15, 16, 15, 15, 14, 16, 16, 16, 13, 17, 15, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 343
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 638 320 [14, 16, 16, 15, 14, 16, 15, 17, 15, 16, 14, 17, 15, 15, 17, 16, 16, 15, 17, 17, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 343 * 343 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
