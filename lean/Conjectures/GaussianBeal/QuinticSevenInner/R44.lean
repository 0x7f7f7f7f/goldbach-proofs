import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL44 : List Nat := [639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651]

set_option maxHeartbeats 0 in
theorem rowsOK44 : ∀ t ∈ rowsL44, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 639
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 639 0 [18, 19, 14, 14, 15, 16, 14, 14, 15, 16, 16, 15, 16, 16, 15, 16, 19, 16, 16, 15, 14, 16, 15, 15, 16, 18, 17, 15, 16, 16, 14, 19, 16, 15, 18, 15, 20, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 639 40 [16, 14, 18, 15, 16, 15, 16, 17, 15, 16, 17, 15, 15, 14, 16, 15, 16, 15, 15, 15, 16, 15, 15, 13, 14, 17, 20, 15, 15, 21, 16, 14, 17, 16, 17, 17, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 639 80 [15, 14, 16, 16, 15, 16, 16, 18, 18, 17, 15, 14, 14, 16, 15, 15, 14, 16, 17, 15, 16, 16, 16, 15, 15, 16, 16, 15, 18, 15, 16, 17, 15, 15, 14, 17, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 639 120 [15, 18, 17, 18, 15, 16, 16, 17, 15, 16, 16, 16, 16, 16, 14, 14, 18, 19, 17, 17, 17, 17, 15, 16, 17, 17, 16, 18, 16, 16, 15, 17, 14, 14, 15, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 639 160 [17, 15, 15, 17, 16, 15, 15, 17, 15, 17, 16, 14, 17, 15, 16, 15, 16, 15, 16, 18, 16, 15, 16, 15, 17, 18, 15, 16, 15, 16, 15, 19, 15, 16, 17, 17, 14, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 639 200 [16, 16, 18, 16, 14, 16, 16, 17, 15, 16, 15, 19, 16, 15, 16, 15, 16, 15, 16, 15, 16, 15, 16, 14, 15, 15, 17, 16, 15, 17, 16, 14, 14, 15, 14, 15, 16, 17, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 639 240 [16, 14, 16, 15, 18, 21, 15, 14, 15, 15, 15, 14, 14, 18, 15, 17, 16, 16, 16, 15, 19, 16, 15, 15, 15, 15, 16, 18, 17, 15, 16, 16, 15, 16, 15, 15, 19, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 639 280 [18, 15, 15, 15, 14, 14, 16, 17, 20, 17, 17, 16, 15, 15, 16, 14, 16, 15, 16, 16, 18, 17, 17, 15, 18, 15, 16, 14, 15, 15, 15, 15, 15, 15, 16, 15, 17, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 341
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 639 320 [14, 18, 17, 16, 15, 20, 17, 17, 17, 16, 17, 16, 16, 16, 16, 14, 15, 16, 19, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 341 * 341 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 640
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 640 0 [17, 15, 17, 15, 15, 16, 15, 15, 15, 15, 14, 17, 15, 15, 17, 16, 16, 16, 14, 17, 15, 16, 17, 15, 15, 15, 16, 17, 14, 16, 15, 18, 17, 19, 16, 15, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 640 40 [15, 14, 15, 16, 14, 16, 15, 16, 17, 17, 16, 16, 14, 15, 16, 15, 16, 15, 16, 15, 15, 17, 14, 15, 16, 19, 16, 15, 17, 16, 14, 19, 16, 16, 15, 16, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 640 80 [15, 18, 17, 18, 18, 14, 15, 17, 17, 15, 18, 14, 15, 16, 17, 17, 16, 17, 14, 19, 15, 16, 15, 17, 15, 18, 19, 15, 17, 15, 18, 16, 16, 17, 15, 17, 17, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 640 120 [17, 16, 16, 15, 17, 18, 16, 15, 15, 16, 17, 16, 15, 15, 14, 16, 14, 17, 16, 16, 16, 16, 15, 15, 15, 17, 16, 15, 20, 18, 18, 15, 16, 15, 13, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 640 160 [15, 16, 14, 17, 18, 14, 15, 16, 14, 16, 15, 17, 16, 15, 16, 14, 17, 15, 16, 17, 15, 17, 15, 16, 15, 15, 17, 15, 16, 16, 16, 14, 14, 16, 16, 14, 16, 15, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 640 200 [15, 16, 15, 15, 15, 16, 16, 14, 14, 18, 16, 16, 14, 17, 15, 15, 23, 16, 15, 14, 14, 16, 15, 17, 15, 15, 18, 15, 16, 21, 16, 16, 15, 18, 18, 17, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 640 240 [17, 15, 16, 16, 16, 15, 14, 16, 16, 15, 15, 15, 17, 14, 16, 15, 17, 16, 17, 16, 15, 15, 16, 15, 15, 17, 15, 16, 15, 15, 15, 15, 15, 14, 16, 17, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 640 280 [14, 14, 16, 16, 15, 15, 15, 16, 15, 16, 15, 14, 14, 16, 16, 15, 16, 17, 17, 17, 16, 18, 17, 17, 15, 17, 14, 17, 15, 17, 17, 17, 17, 15, 14, 14, 17, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 339
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 640 320 [17, 15, 15, 16, 14, 13, 16, 16, 18, 15, 16, 14, 16, 17, 15, 14, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 339 * 339 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 641
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 641 0 [18, 16, 15, 16, 18, 15, 18, 18, 19, 16, 17, 16, 16, 15, 14, 15, 16, 15, 16, 16, 15, 18, 15, 17, 17, 16, 16, 15, 17, 15, 16, 14, 15, 15, 17, 14, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 641 40 [15, 18, 15, 17, 17, 17, 18, 17, 17, 16, 18, 16, 15, 15, 19, 15, 17, 17, 16, 16, 15, 18, 15, 18, 16, 16, 17, 16, 16, 18, 15, 19, 16, 16, 15, 15, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 641 80 [21, 16, 16, 16, 18, 14, 16, 14, 18, 16, 19, 15, 14, 15, 16, 15, 16, 17, 16, 16, 17, 15, 15, 17, 20, 15, 15, 16, 15, 16, 15, 19, 15, 13, 15, 15, 16, 18, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 641 120 [14, 16, 16, 16, 15, 17, 18, 16, 15, 16, 17, 15, 15, 20, 18, 15, 15, 15, 16, 17, 16, 14, 13, 17, 17, 16, 16, 15, 16, 15, 17, 15, 16, 17, 13, 16, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 641 160 [16, 15, 16, 15, 16, 15, 18, 15, 17, 14, 15, 16, 17, 16, 14, 14, 15, 16, 15, 15, 17, 15, 15, 21, 15, 18, 16, 19, 16, 16, 17, 15, 14, 19, 18, 20, 15, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 641 200 [16, 16, 14, 15, 16, 16, 16, 15, 15, 14, 16, 15, 15, 14, 14, 14, 15, 18, 14, 16, 14, 14, 17, 15, 14, 17, 17, 15, 15, 17, 14, 16, 16, 17, 18, 17, 15, 17, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 641 240 [16, 18, 21, 15, 16, 17, 15, 19, 16, 16, 16, 18, 16, 16, 15, 16, 15, 16, 15, 17, 15, 15, 18, 14, 14, 16, 19, 16, 15, 14, 15, 17, 16, 14, 17, 15, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 641 280 [16, 16, 16, 17, 15, 15, 15, 19, 16, 16, 16, 15, 19, 16, 16, 15, 16, 16, 17, 16, 20, 16, 17, 15, 17, 17, 14, 16, 18, 19, 15, 15, 16, 15, 15, 17, 17, 15, 20, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 337
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 641 320 [16, 17, 15, 17, 14, 15, 16, 15, 16, 15, 15, 15, 16, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 337 * 337 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 642
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 642 0 [17, 17, 14, 17, 15, 15, 17, 16, 16, 15, 14, 17, 17, 14, 15, 15, 16, 17, 16, 16, 18, 14, 15, 14, 14, 15, 16, 16, 16, 16, 14, 14, 16, 19, 18, 15, 15, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 642 40 [14, 15, 17, 19, 15, 15, 17, 18, 14, 15, 16, 14, 16, 16, 17, 15, 15, 15, 14, 15, 17, 16, 16, 13, 16, 16, 17, 14, 15, 14, 15, 15, 16, 15, 15, 17, 20, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 642 80 [15, 14, 14, 16, 16, 16, 16, 17, 16, 16, 19, 14, 14, 17, 15, 17, 17, 14, 16, 17, 20, 14, 15, 15, 19, 16, 16, 16, 16, 15, 15, 16, 17, 16, 15, 14, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 642 120 [17, 16, 17, 17, 15, 14, 15, 17, 15, 17, 16, 16, 14, 20, 16, 16, 18, 16, 15, 16, 15, 17, 15, 14, 18, 15, 18, 17, 15, 15, 19, 15, 16, 14, 15, 17, 16, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 642 160 [17, 15, 14, 15, 18, 16, 16, 18, 18, 15, 15, 15, 16, 15, 16, 15, 14, 15, 16, 17, 15, 14, 16, 16, 16, 13, 14, 15, 17, 14, 16, 16, 15, 16, 17, 15, 17, 15, 18, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 642 200 [16, 17, 16, 15, 15, 15, 15, 17, 16, 16, 15, 16, 16, 16, 17, 17, 17, 16, 15, 15, 16, 15, 17, 16, 13, 15, 15, 16, 16, 16, 16, 14, 16, 16, 14, 15, 19, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 642 240 [17, 15, 15, 17, 15, 16, 15, 15, 15, 15, 16, 14, 15, 16, 14, 16, 16, 16, 15, 15, 15, 16, 16, 14, 15, 15, 18, 17, 14, 15, 16, 15, 16, 15, 15, 15, 19, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 642 280 [16, 17, 17, 15, 17, 15, 15, 18, 16, 17, 14, 15, 16, 16, 16, 15, 17, 16, 15, 16, 16, 15, 17, 14, 16, 17, 17, 15, 15, 16, 15, 17, 15, 16, 16, 14, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 335
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 642 320 [14, 15, 15, 15, 14, 16, 15, 17, 16, 16, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 335 * 335 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 643
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 643 0 [16, 16, 15, 20, 16, 16, 16, 17, 14, 17, 15, 16, 17, 15, 15, 16, 16, 16, 16, 15, 17, 16, 15, 16, 15, 16, 17, 15, 17, 16, 16, 14, 15, 17, 15, 16, 18, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 643 40 [14, 16, 15, 16, 16, 14, 15, 16, 13, 16, 16, 14, 14, 17, 15, 20, 15, 15, 16, 15, 16, 16, 16, 15, 18, 14, 16, 16, 14, 16, 15, 15, 15, 15, 14, 14, 15, 20, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 643 80 [17, 16, 16, 19, 16, 16, 17, 16, 15, 16, 15, 18, 14, 15, 18, 17, 18, 18, 15, 14, 15, 16, 16, 15, 17, 16, 16, 15, 18, 16, 18, 15, 15, 15, 16, 16, 15, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 643 120 [15, 15, 16, 17, 15, 17, 14, 15, 15, 15, 15, 14, 15, 16, 17, 14, 14, 17, 15, 17, 17, 16, 17, 16, 19, 14, 17, 16, 17, 18, 17, 16, 15, 16, 16, 15, 15, 15, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 643 160 [15, 15, 15, 16, 14, 21, 16, 16, 15, 16, 15, 18, 14, 17, 15, 16, 15, 18, 16, 16, 15, 16, 18, 17, 15, 17, 15, 16, 15, 20, 16, 15, 16, 15, 14, 18, 14, 16, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 643 200 [14, 16, 16, 15, 16, 16, 18, 16, 17, 16, 17, 15, 16, 19, 15, 15, 16, 15, 16, 14, 19, 17, 16, 18, 18, 15, 18, 15, 16, 15, 15, 15, 16, 19, 17, 16, 14, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 643 240 [15, 16, 15, 15, 17, 16, 14, 15, 16, 15, 16, 16, 15, 15, 16, 14, 16, 14, 16, 15, 18, 15, 21, 15, 17, 17, 17, 14, 16, 16, 17, 17, 17, 16, 15, 14, 14, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 643 280 [17, 18, 15, 15, 17, 17, 16, 19, 15, 17, 15, 14, 15, 16, 14, 17, 15, 14, 16, 16, 15, 16, 16, 16, 16, 16, 16, 14, 15, 16, 17, 16, 16, 15, 18, 15, 15, 21, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 333
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 643 320 [15, 16, 15, 16, 15, 16, 17, 18, 16, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 333 * 333 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 644
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 644 0 [16, 15, 15, 14, 16, 17, 16, 16, 14, 17, 16, 18, 19, 15, 14, 16, 15, 16, 17, 15, 16, 18, 16, 17, 19, 14, 16, 14, 16, 15, 15, 15, 17, 15, 15, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 644 40 [15, 15, 16, 14, 17, 16, 18, 17, 17, 14, 18, 18, 15, 17, 16, 17, 16, 16, 15, 16, 15, 15, 15, 16, 14, 15, 17, 15, 16, 14, 14, 17, 15, 14, 17, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 644 80 [16, 15, 16, 17, 16, 16, 16, 15, 15, 15, 17, 15, 15, 15, 16, 16, 15, 16, 15, 17, 17, 16, 16, 15, 21, 16, 14, 18, 16, 17, 15, 15, 16, 15, 16, 16, 17, 17, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 644 120 [16, 18, 15, 14, 16, 18, 15, 18, 16, 16, 15, 17, 19, 16, 14, 16, 15, 16, 16, 16, 17, 18, 17, 16, 16, 16, 14, 15, 19, 14, 16, 17, 16, 16, 16, 18, 14, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 644 160 [17, 15, 17, 15, 14, 15, 16, 16, 15, 16, 15, 14, 16, 18, 16, 14, 17, 14, 16, 14, 14, 15, 15, 14, 17, 17, 14, 15, 17, 15, 15, 15, 16, 17, 15, 14, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 644 200 [16, 16, 15, 15, 16, 16, 16, 15, 16, 16, 17, 15, 15, 16, 18, 17, 17, 16, 15, 19, 19, 18, 15, 18, 15, 14, 16, 16, 14, 15, 15, 15, 16, 16, 18, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 644 240 [15, 15, 14, 15, 15, 17, 17, 14, 18, 16, 15, 15, 16, 15, 14, 20, 14, 17, 15, 15, 15, 15, 16, 15, 15, 18, 19, 18, 15, 16, 17, 14, 15, 17, 16, 16, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 644 280 [15, 14, 16, 16, 16, 15, 14, 15, 16, 14, 15, 17, 15, 15, 15, 16, 16, 15, 14, 16, 15, 15, 14, 14, 17, 15, 16, 16, 14, 16, 16, 15, 17, 16, 14, 15, 21, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 331
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 644 320 [16, 14, 17, 14, 15, 16, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 331 * 331 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 645
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 645 0 [15, 17, 16, 14, 14, 15, 18, 14, 18, 15, 17, 16, 14, 16, 14, 16, 16, 15, 15, 16, 17, 18, 17, 17, 16, 15, 16, 15, 16, 15, 14, 16, 16, 19, 16, 13, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 645 40 [15, 15, 16, 16, 16, 18, 15, 16, 15, 16, 16, 17, 16, 15, 17, 17, 15, 17, 14, 15, 16, 15, 16, 17, 15, 17, 15, 16, 15, 15, 15, 15, 16, 16, 15, 15, 17, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 645 80 [16, 18, 15, 16, 15, 16, 15, 15, 16, 16, 16, 16, 18, 15, 17, 16, 17, 18, 14, 20, 17, 15, 16, 16, 15, 16, 17, 14, 16, 15, 15, 18, 17, 14, 15, 14, 16, 19, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 645 120 [15, 17, 15, 16, 16, 16, 16, 15, 15, 17, 17, 16, 15, 16, 17, 16, 15, 15, 15, 15, 15, 16, 15, 18, 17, 13, 16, 15, 13, 17, 15, 14, 15, 15, 15, 15, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 645 160 [22, 14, 15, 16, 16, 16, 17, 16, 15, 15, 18, 16, 15, 15, 15, 18, 14, 17, 15, 19, 15, 16, 15, 15, 16, 16, 17, 18, 16, 18, 15, 15, 18, 18, 15, 15, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 645 200 [16, 15, 16, 16, 16, 16, 15, 17, 15, 15, 17, 18, 16, 15, 16, 15, 19, 17, 14, 15, 21, 19, 15, 18, 15, 19, 16, 17, 15, 16, 16, 16, 16, 14, 16, 16, 19, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 645 240 [15, 15, 17, 16, 14, 16, 16, 16, 16, 18, 17, 15, 16, 16, 17, 16, 16, 15, 19, 15, 16, 16, 19, 15, 15, 14, 16, 17, 16, 18, 14, 16, 16, 17, 16, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 645 280 [14, 17, 15, 16, 16, 15, 16, 17, 16, 15, 14, 16, 15, 18, 15, 17, 17, 15, 16, 16, 15, 19, 15, 15, 18, 15, 16, 18, 15, 17, 17, 15, 15, 17, 16, 17, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 330
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 645 320 [16, 15, 18, 19, 16, 15, 16, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 330 * 330 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 646
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 646 0 [16, 15, 17, 15, 16, 15, 15, 16, 18, 17, 17, 14, 15, 17, 21, 14, 17, 19, 14, 17, 18, 16, 16, 14, 14, 14, 15, 17, 15, 14, 16, 15, 15, 16, 16, 17, 14, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 646 40 [14, 19, 14, 18, 18, 16, 19, 14, 15, 17, 16, 17, 16, 16, 17, 16, 16, 14, 16, 15, 16, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 16, 16, 17, 16, 15, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 646 80 [17, 17, 17, 15, 15, 15, 15, 15, 16, 18, 14, 18, 16, 18, 16, 18, 20, 15, 15, 16, 19, 19, 15, 16, 18, 16, 18, 16, 17, 16, 15, 17, 16, 16, 15, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 646 120 [16, 18, 17, 15, 15, 15, 15, 15, 15, 17, 15, 16, 18, 16, 17, 16, 17, 16, 16, 17, 15, 15, 17, 17, 15, 15, 14, 16, 15, 17, 15, 16, 16, 16, 16, 15, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 646 160 [15, 15, 18, 15, 14, 15, 16, 19, 15, 15, 16, 15, 14, 16, 17, 16, 15, 15, 16, 15, 17, 15, 15, 18, 16, 16, 18, 15, 16, 14, 23, 19, 16, 15, 16, 17, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 646 200 [16, 16, 17, 16, 17, 16, 14, 14, 15, 14, 15, 16, 16, 15, 18, 16, 15, 15, 14, 15, 14, 14, 15, 17, 15, 15, 17, 16, 15, 17, 14, 15, 15, 16, 15, 18, 18, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 646 240 [16, 15, 16, 17, 16, 18, 15, 19, 14, 15, 15, 16, 17, 16, 18, 17, 15, 15, 16, 15, 16, 15, 15, 14, 14, 14, 17, 14, 17, 14, 16, 15, 16, 15, 14, 16, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 646 280 [17, 14, 14, 14, 17, 18, 15, 14, 17, 17, 15, 17, 18, 15, 16, 17, 16, 15, 15, 17, 17, 16, 14, 15, 15, 19, 15, 15, 16, 16, 17, 14, 16, 18, 16, 15, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 328
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 646 320 [14, 16, 16, 16, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 328 * 328 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 647
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 647 0 [14, 15, 16, 17, 14, 17, 15, 17, 18, 14, 16, 19, 14, 16, 15, 15, 14, 16, 15, 15, 16, 14, 15, 15, 17, 16, 15, 16, 15, 14, 14, 15, 15, 15, 15, 16, 14, 16, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 647 40 [16, 16, 15, 18, 16, 15, 17, 15, 17, 18, 17, 16, 15, 16, 15, 16, 18, 16, 16, 18, 19, 15, 16, 15, 17, 14, 18, 14, 16, 16, 16, 15, 16, 16, 16, 14, 16, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 647 80 [16, 16, 15, 16, 15, 16, 18, 15, 15, 16, 17, 14, 14, 16, 16, 15, 16, 14, 16, 16, 16, 19, 18, 16, 17, 18, 18, 15, 14, 17, 15, 16, 16, 17, 14, 15, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 647 120 [16, 23, 14, 16, 16, 17, 16, 19, 16, 15, 15, 17, 15, 16, 16, 16, 15, 15, 19, 15, 16, 17, 15, 16, 15, 15, 16, 14, 18, 16, 16, 18, 15, 17, 17, 16, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 647 160 [16, 14, 14, 16, 16, 17, 16, 16, 18, 15, 17, 16, 16, 14, 15, 15, 15, 15, 19, 16, 15, 16, 17, 16, 16, 17, 17, 14, 18, 14, 15, 15, 17, 16, 17, 15, 14, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 647 200 [15, 16, 16, 15, 15, 16, 16, 15, 14, 14, 15, 16, 15, 15, 14, 15, 15, 15, 17, 15, 15, 15, 15, 15, 16, 17, 17, 17, 16, 15, 15, 17, 16, 16, 16, 16, 18, 16, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 647 240 [15, 17, 16, 16, 15, 15, 20, 15, 15, 17, 15, 17, 16, 16, 16, 19, 15, 17, 15, 15, 18, 15, 15, 15, 17, 17, 16, 16, 15, 16, 17, 16, 19, 15, 16, 15, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 647 280 [15, 19, 17, 15, 14, 16, 14, 17, 17, 17, 15, 14, 16, 16, 17, 16, 17, 15, 15, 15, 17, 15, 16, 19, 15, 17, 16, 16, 15, 15, 16, 17, 16, 15, 15, 15, 16, 15, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 326
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 647 320 [14, 17, 17, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 326 * 326 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 648
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 648 0 [18, 14, 15, 15, 16, 17, 16, 15, 17, 16, 16, 15, 17, 16, 15, 14, 15, 14, 16, 16, 17, 15, 17, 18, 18, 16, 15, 17, 15, 15, 15, 15, 15, 14, 18, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 648 40 [15, 15, 15, 18, 17, 15, 15, 18, 16, 16, 15, 16, 16, 14, 14, 17, 17, 17, 14, 13, 16, 16, 18, 15, 15, 16, 15, 15, 16, 18, 19, 16, 17, 16, 16, 16, 17, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 648 80 [15, 15, 16, 16, 17, 17, 15, 14, 17, 14, 16, 15, 17, 17, 15, 17, 16, 16, 17, 16, 16, 18, 16, 14, 16, 15, 15, 15, 17, 17, 21, 17, 19, 15, 16, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 648 120 [15, 17, 16, 15, 14, 14, 16, 16, 15, 15, 17, 16, 15, 16, 20, 14, 17, 16, 15, 16, 17, 14, 17, 18, 19, 16, 16, 16, 15, 16, 17, 15, 16, 14, 15, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 648 160 [16, 16, 19, 15, 15, 15, 16, 14, 15, 15, 17, 17, 15, 16, 17, 14, 15, 15, 15, 14, 14, 14, 15, 16, 15, 17, 15, 16, 15, 16, 15, 15, 14, 18, 15, 18, 18, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 648 200 [15, 15, 15, 16, 16, 17, 15, 16, 14, 15, 17, 16, 16, 17, 16, 17, 15, 15, 13, 14, 17, 16, 17, 18, 15, 17, 17, 16, 15, 15, 15, 16, 16, 17, 16, 16, 14, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 648 240 [15, 14, 14, 15, 16, 15, 14, 15, 16, 16, 17, 19, 14, 15, 14, 14, 16, 16, 18, 17, 16, 15, 15, 15, 15, 16, 15, 15, 18, 14, 19, 18, 17, 16, 16, 16, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 648 280 [16, 16, 17, 17, 16, 18, 15, 15, 15, 17, 15, 16, 16, 18, 15, 16, 19, 16, 15, 15, 18, 16, 15, 15, 16, 18, 14, 15, 17, 14, 15, 16, 16, 15, 16, 15, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 324
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 648 320 [16, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 324 * 324 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 649
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 649 0 [15, 16, 15, 16, 18, 14, 15, 17, 15, 14, 18, 16, 17, 14, 14, 15, 16, 16, 15, 18, 15, 16, 15, 19, 16, 16, 16, 18, 17, 16, 15, 15, 15, 16, 16, 15, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 649 40 [15, 16, 16, 15, 16, 18, 15, 14, 15, 15, 16, 15, 17, 15, 16, 16, 17, 15, 17, 16, 15, 15, 18, 16, 15, 15, 16, 13, 16, 14, 14, 14, 19, 17, 16, 13, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 649 80 [16, 18, 18, 15, 16, 15, 16, 17, 19, 16, 15, 15, 17, 18, 16, 19, 17, 16, 15, 17, 14, 15, 17, 14, 15, 16, 16, 16, 15, 17, 17, 16, 16, 14, 16, 15, 14, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 649 120 [15, 17, 16, 17, 15, 15, 16, 14, 15, 15, 14, 14, 15, 17, 14, 16, 13, 16, 16, 16, 14, 14, 17, 16, 18, 18, 20, 17, 16, 16, 15, 16, 16, 15, 15, 18, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 649 160 [17, 16, 14, 18, 15, 16, 17, 16, 18, 16, 17, 17, 17, 15, 17, 15, 16, 15, 14, 16, 16, 15, 16, 15, 16, 15, 16, 16, 15, 16, 17, 16, 14, 14, 16, 14, 15, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 649 200 [15, 14, 15, 16, 17, 15, 16, 15, 15, 16, 17, 15, 16, 15, 16, 15, 16, 15, 15, 16, 15, 16, 16, 16, 17, 16, 13, 16, 16, 15, 15, 16, 16, 15, 14, 14, 16, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 649 240 [14, 14, 17, 18, 16, 18, 15, 16, 16, 15, 15, 16, 16, 13, 15, 18, 15, 15, 14, 15, 16, 15, 14, 17, 16, 15, 16, 16, 14, 16, 15, 16, 15, 16, 16, 18, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 649 280 [17, 15, 16, 15, 15, 16, 14, 15, 15, 17, 16, 16, 15, 15, 16, 18, 14, 15, 15, 15, 16, 15, 16, 15, 15, 16, 15, 16, 16, 15, 16, 15, 15, 15, 15, 14, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 322
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 649 320 [15, 22] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 322 * 322 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 650
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 650 0 [18, 15, 17, 14, 15, 15, 14, 16, 15, 18, 18, 14, 15, 15, 17, 16, 16, 16, 18, 15, 16, 15, 16, 15, 14, 16, 16, 18, 15, 16, 15, 14, 15, 16, 17, 16, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 650 40 [15, 15, 15, 16, 15, 16, 18, 17, 14, 17, 15, 16, 14, 15, 16, 18, 17, 17, 16, 16, 17, 17, 15, 16, 15, 17, 14, 15, 15, 16, 16, 15, 16, 16, 20, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 650 80 [14, 15, 16, 17, 15, 15, 15, 15, 16, 15, 14, 16, 15, 13, 17, 15, 17, 15, 15, 15, 17, 15, 14, 18, 16, 16, 14, 16, 16, 15, 16, 15, 16, 16, 18, 17, 14, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 650 120 [15, 15, 16, 16, 15, 17, 16, 17, 15, 16, 17, 15, 17, 16, 17, 15, 20, 17, 15, 15, 16, 14, 15, 15, 15, 16, 15, 17, 19, 15, 15, 15, 15, 18, 15, 16, 15, 19, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 650 160 [15, 14, 15, 17, 15, 16, 15, 19, 16, 16, 16, 16, 14, 16, 14, 17, 16, 14, 15, 17, 14, 16, 16, 18, 17, 15, 16, 16, 17, 15, 15, 16, 15, 16, 18, 16, 18, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 650 200 [17, 15, 15, 16, 22, 16, 16, 15, 17, 17, 17, 16, 16, 16, 16, 15, 16, 14, 17, 15, 15, 16, 14, 15, 15, 15, 18, 16, 17, 15, 15, 16, 18, 15, 17, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 650 240 [16, 14, 15, 14, 16, 16, 15, 15, 15, 17, 16, 15, 16, 14, 15, 16, 18, 15, 19, 16, 17, 18, 17, 16, 14, 15, 16, 15, 15, 15, 17, 16, 15, 14, 14, 18, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 650 280 [14, 15, 16, 16, 13, 14, 14, 15, 17, 15, 16, 14, 17, 14, 17, 15, 14, 17, 16, 14, 16, 17, 20, 16, 15, 17, 15, 16, 17, 15, 19, 14, 16, 15, 16, 17, 15, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 320 * 320 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 651
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 651 0 [15, 17, 15, 19, 16, 15, 17, 17, 16, 16, 16, 16, 17, 16, 15, 15, 16, 14, 15, 15, 18, 15, 16, 23, 15, 16, 14, 16, 17, 14, 15, 15, 14, 17, 18, 17, 17, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 651 40 [15, 15, 16, 17, 16, 16, 18, 17, 15, 17, 16, 15, 15, 17, 17, 16, 15, 16, 15, 15, 16, 15, 18, 16, 15, 14, 19, 15, 16, 14, 17, 16, 18, 18, 14, 16, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 651 80 [16, 14, 14, 16, 17, 16, 15, 16, 17, 15, 17, 15, 14, 15, 17, 18, 15, 14, 16, 15, 16, 15, 14, 15, 15, 14, 15, 16, 16, 18, 17, 16, 17, 15, 14, 15, 18, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 651 120 [14, 17, 15, 16, 14, 16, 16, 15, 15, 15, 15, 16, 15, 16, 17, 15, 15, 15, 15, 15, 15, 15, 14, 17, 16, 18, 17, 15, 16, 14, 16, 14, 15, 13, 14, 15, 15, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 651 160 [16, 16, 14, 16, 16, 16, 15, 17, 17, 19, 17, 15, 15, 17, 16, 15, 15, 17, 17, 17, 15, 17, 17, 15, 17, 15, 19, 16, 16, 16, 19, 15, 16, 15, 17, 17, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 651 200 [16, 16, 18, 17, 15, 15, 15, 18, 16, 15, 18, 15, 15, 15, 16, 15, 15, 15, 15, 16, 16, 15, 16, 14, 15, 16, 15, 15, 16, 16, 15, 16, 18, 17, 16, 16, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 651 240 [15, 15, 15, 16, 14, 17, 16, 14, 16, 15, 15, 16, 15, 18, 19, 16, 15, 16, 18, 16, 16, 18, 20, 16, 15, 17, 16, 17, 16, 16, 15, 15, 16, 15, 18, 15, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 317
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 651 280 [15, 18, 15, 17, 15, 17, 16, 15, 16, 16, 18, 16, 19, 16, 16, 16, 15, 17, 15, 16, 17, 15, 14, 14, 15, 16, 17, 16, 17, 17, 15, 17, 22, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 317 * 317 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
