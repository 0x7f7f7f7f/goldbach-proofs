import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL46 : List Nat := [666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681]

set_option maxHeartbeats 0 in
theorem rowsOK46 : ∀ t ∈ rowsL46, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 666
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 666 0 [19, 14, 14, 15, 16, 16, 17, 17, 15, 17, 14, 14, 16, 14, 15, 17, 16, 14, 15, 16, 17, 15, 14, 15, 15, 17, 15, 17, 15, 15, 15, 18, 17, 17, 17, 17, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 666 40 [18, 15, 17, 16, 16, 14, 17, 15, 17, 14, 13, 17, 16, 15, 15, 17, 16, 14, 16, 17, 14, 15, 15, 15, 15, 16, 16, 15, 16, 15, 16, 18, 15, 18, 14, 20, 16, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 666 80 [18, 17, 16, 15, 14, 16, 15, 16, 16, 16, 15, 18, 17, 15, 15, 18, 16, 16, 16, 15, 15, 18, 16, 16, 13, 17, 17, 16, 15, 15, 16, 14, 14, 16, 15, 17, 16, 19, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 666 120 [14, 15, 16, 14, 16, 16, 16, 16, 17, 16, 16, 17, 18, 15, 16, 14, 16, 18, 14, 16, 14, 18, 16, 16, 15, 16, 17, 18, 16, 17, 17, 16, 18, 15, 16, 15, 15, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 666 160 [16, 15, 16, 15, 17, 14, 15, 15, 16, 16, 15, 15, 17, 14, 16, 15, 20, 16, 18, 17, 16, 15, 14, 16, 15, 16, 15, 15, 16, 16, 16, 17, 15, 14, 15, 14, 14, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 666 200 [16, 14, 16, 15, 15, 16, 17, 17, 17, 16, 20, 17, 15, 17, 15, 15, 15, 16, 15, 15, 17, 15, 15, 15, 16, 17, 18, 16, 15, 17, 15, 14, 15, 14, 14, 17, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 666 240 [16, 17, 15, 14, 18, 16, 15, 16, 17, 17, 16, 19, 17, 15, 17, 18, 17, 14, 17, 15, 16, 16, 17, 18, 15, 15, 16, 15, 16, 17, 19, 16, 17, 16, 17, 16, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 285
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 666 280 [17, 18, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 285 * 285 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 667
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 667 0 [14, 17, 15, 16, 15, 17, 16, 16, 19, 14, 14, 18, 18, 16, 21, 17, 16, 15, 15, 17, 16, 21, 18, 17, 14, 15, 16, 14, 14, 15, 17, 17, 15, 14, 17, 16, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 667 40 [15, 15, 16, 14, 15, 19, 17, 18, 17, 15, 17, 15, 14, 17, 16, 15, 15, 15, 18, 15, 16, 15, 19, 15, 17, 16, 14, 17, 16, 17, 15, 14, 16, 16, 17, 16, 17, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 667 80 [16, 15, 16, 16, 16, 15, 15, 16, 14, 14, 17, 16, 16, 16, 16, 14, 16, 16, 17, 15, 15, 17, 16, 17, 16, 16, 16, 18, 17, 17, 15, 15, 16, 16, 15, 14, 15, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 667 120 [19, 14, 15, 16, 17, 16, 17, 14, 20, 16, 18, 14, 16, 14, 17, 17, 15, 17, 15, 16, 18, 16, 16, 16, 16, 16, 13, 15, 17, 15, 15, 16, 18, 17, 15, 13, 14, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 667 160 [15, 15, 19, 15, 16, 15, 14, 15, 15, 16, 15, 15, 14, 14, 15, 17, 15, 15, 15, 16, 15, 18, 17, 14, 15, 17, 15, 16, 15, 19, 15, 17, 15, 15, 14, 14, 16, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 667 200 [16, 17, 16, 15, 16, 16, 15, 16, 14, 16, 15, 15, 15, 19, 18, 15, 16, 16, 15, 15, 16, 16, 19, 19, 16, 18, 15, 16, 16, 15, 16, 16, 16, 16, 19, 16, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 667 240 [16, 15, 15, 16, 15, 16, 16, 15, 17, 16, 16, 14, 16, 15, 22, 20, 15, 15, 19, 16, 16, 19, 15, 17, 14, 15, 16, 17, 16, 15, 17, 14, 16, 16, 15, 16, 16, 13, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 282
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 667 280 [14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 282 * 282 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 668
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 668 0 [17, 15, 16, 16, 17, 16, 15, 17, 14, 14, 16, 15, 14, 15, 15, 18, 17, 16, 16, 19, 16, 14, 16, 14, 14, 15, 17, 17, 16, 15, 15, 19, 15, 14, 18, 15, 16, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 668 40 [14, 16, 18, 15, 16, 16, 17, 15, 16, 15, 15, 16, 15, 17, 17, 16, 17, 17, 21, 15, 15, 16, 18, 14, 17, 15, 17, 15, 18, 15, 16, 17, 15, 17, 15, 16, 18, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 668 80 [17, 16, 14, 14, 17, 16, 17, 14, 15, 15, 16, 16, 15, 15, 14, 15, 15, 15, 20, 15, 15, 15, 16, 23, 16, 17, 15, 16, 17, 17, 18, 15, 18, 16, 18, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 668 120 [16, 16, 16, 15, 16, 15, 18, 15, 15, 16, 19, 13, 17, 15, 17, 15, 15, 16, 16, 17, 15, 17, 15, 17, 15, 15, 18, 14, 15, 14, 15, 16, 17, 17, 14, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 668 160 [15, 14, 16, 16, 16, 16, 14, 17, 17, 15, 16, 18, 16, 16, 16, 16, 15, 16, 17, 16, 16, 16, 15, 17, 18, 17, 17, 15, 16, 15, 17, 17, 16, 16, 14, 16, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 668 200 [14, 16, 15, 15, 14, 19, 15, 16, 15, 15, 17, 17, 15, 15, 16, 14, 16, 15, 14, 17, 16, 14, 15, 15, 20, 18, 15, 15, 15, 17, 15, 15, 15, 16, 16, 15, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 668 240 [18, 17, 17, 16, 16, 16, 17, 17, 22, 16, 20, 18, 17, 15, 17, 16, 15, 16, 15, 15, 16, 14, 16, 18, 16, 15, 16, 15, 18, 16, 15, 15, 15, 17, 15, 14, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 280 * 280 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 669
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 669 0 [15, 18, 16, 16, 14, 15, 14, 16, 16, 15, 15, 16, 14, 16, 17, 14, 15, 14, 20, 14, 16, 16, 16, 14, 15, 17, 17, 16, 19, 16, 18, 16, 14, 14, 14, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 669 40 [15, 14, 16, 17, 15, 15, 15, 16, 18, 16, 17, 15, 17, 18, 20, 15, 17, 16, 15, 16, 18, 17, 16, 14, 17, 17, 16, 15, 15, 18, 16, 15, 16, 17, 15, 16, 18, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 669 80 [15, 15, 18, 15, 16, 16, 17, 17, 15, 14, 15, 15, 15, 14, 15, 16, 17, 15, 15, 14, 15, 16, 15, 15, 15, 16, 16, 14, 15, 14, 17, 15, 18, 16, 17, 16, 14, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 669 120 [16, 15, 17, 15, 16, 15, 14, 13, 15, 16, 16, 18, 18, 14, 16, 17, 16, 16, 18, 16, 15, 16, 17, 15, 15, 17, 16, 17, 16, 15, 15, 14, 16, 15, 14, 15, 14, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 669 160 [15, 16, 16, 16, 18, 15, 14, 16, 16, 17, 15, 16, 16, 15, 15, 17, 19, 15, 15, 18, 16, 16, 18, 16, 17, 14, 16, 16, 15, 16, 16, 16, 16, 15, 17, 14, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 669 200 [15, 15, 15, 15, 15, 15, 18, 16, 16, 15, 15, 19, 15, 14, 16, 19, 15, 18, 15, 16, 15, 14, 15, 16, 15, 15, 17, 16, 14, 14, 18, 17, 15, 18, 15, 17, 18, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 277
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 669 240 [15, 16, 15, 16, 15, 18, 15, 16, 16, 16, 16, 16, 17, 19, 16, 17, 15, 19, 16, 15, 15, 15, 19, 14, 14, 17, 16, 14, 16, 18, 16, 18, 15, 13, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 277 * 277 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 670
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 670 0 [15, 16, 16, 17, 15, 16, 16, 14, 15, 18, 17, 18, 16, 15, 15, 20, 17, 15, 15, 16, 17, 15, 16, 16, 15, 17, 18, 14, 15, 17, 16, 15, 15, 15, 14, 17, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 670 40 [15, 19, 15, 14, 16, 16, 13, 16, 14, 16, 15, 16, 14, 19, 16, 14, 15, 15, 16, 17, 14, 19, 14, 16, 15, 15, 13, 17, 17, 15, 14, 14, 16, 17, 17, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 670 80 [16, 19, 15, 15, 15, 16, 17, 15, 14, 15, 16, 17, 16, 16, 15, 16, 15, 15, 16, 15, 15, 18, 16, 17, 14, 16, 17, 15, 19, 14, 15, 15, 16, 15, 16, 18, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 670 120 [16, 19, 15, 17, 16, 17, 15, 14, 14, 16, 15, 14, 14, 17, 14, 17, 19, 16, 15, 15, 17, 15, 16, 14, 16, 17, 16, 15, 14, 16, 16, 15, 16, 16, 17, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 670 160 [14, 16, 19, 16, 18, 15, 18, 15, 15, 15, 15, 16, 15, 15, 19, 15, 16, 14, 15, 16, 16, 15, 14, 16, 15, 17, 15, 15, 15, 16, 16, 17, 14, 16, 15, 15, 15, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 670 200 [14, 15, 15, 17, 15, 16, 14, 17, 18, 15, 16, 15, 15, 14, 16, 17, 20, 16, 16, 15, 15, 16, 17, 15, 16, 15, 17, 15, 15, 14, 17, 15, 15, 17, 16, 16, 14, 22, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 275
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 670 240 [15, 16, 16, 15, 16, 15, 16, 15, 16, 14, 16, 15, 15, 16, 18, 15, 17, 15, 16, 17, 16, 14, 15, 15, 17, 14, 15, 15, 15, 18, 17, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 275 * 275 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 671
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 671 0 [15, 14, 15, 16, 16, 14, 17, 15, 15, 19, 15, 17, 17, 16, 20, 18, 15, 14, 15, 16, 14, 15, 15, 17, 14, 17, 20, 17, 17, 17, 15, 17, 16, 18, 14, 16, 17, 14, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 671 40 [15, 15, 15, 19, 17, 15, 17, 18, 16, 15, 16, 17, 17, 15, 17, 17, 16, 14, 15, 16, 18, 16, 15, 14, 15, 15, 15, 15, 16, 15, 17, 15, 15, 14, 16, 17, 15, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 671 80 [13, 15, 18, 16, 18, 16, 17, 14, 16, 18, 19, 16, 17, 16, 16, 17, 15, 17, 18, 16, 17, 16, 15, 16, 17, 15, 14, 15, 16, 16, 15, 15, 15, 15, 14, 13, 14, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 671 120 [16, 15, 15, 15, 15, 17, 16, 15, 17, 14, 15, 19, 17, 16, 14, 15, 15, 16, 14, 15, 18, 15, 16, 16, 18, 15, 16, 15, 15, 15, 16, 16, 15, 17, 15, 16, 14, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 671 160 [18, 17, 18, 17, 16, 19, 16, 14, 16, 15, 16, 15, 18, 15, 18, 16, 14, 16, 15, 16, 16, 17, 15, 15, 14, 17, 15, 17, 17, 16, 13, 16, 17, 17, 16, 15, 16, 19, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 671 200 [14, 17, 16, 15, 15, 16, 17, 18, 16, 14, 16, 16, 18, 17, 17, 16, 19, 17, 15, 18, 15, 16, 16, 17, 14, 16, 16, 17, 15, 17, 16, 17, 15, 18, 18, 16, 14, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 273
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 671 240 [16, 18, 17, 15, 19, 15, 15, 16, 15, 14, 18, 14, 16, 16, 15, 14, 15, 15, 16, 17, 16, 14, 16, 15, 15, 17, 16, 15, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 273 * 273 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 672
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 672 0 [15, 16, 15, 16, 15, 14, 14, 14, 14, 18, 16, 15, 15, 16, 17, 16, 15, 16, 14, 16, 17, 15, 18, 15, 17, 16, 15, 16, 15, 16, 16, 16, 17, 18, 17, 16, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 672 40 [16, 16, 15, 14, 16, 15, 16, 16, 16, 17, 15, 15, 14, 16, 16, 15, 17, 17, 16, 16, 17, 15, 18, 18, 19, 18, 15, 15, 16, 16, 15, 17, 16, 18, 19, 15, 18, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 672 80 [15, 18, 18, 19, 16, 17, 16, 17, 15, 19, 15, 15, 15, 17, 17, 15, 17, 20, 15, 19, 15, 15, 17, 16, 14, 14, 14, 15, 18, 16, 15, 18, 18, 14, 15, 17, 19, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 672 120 [16, 16, 16, 14, 18, 15, 16, 14, 15, 15, 15, 15, 15, 15, 18, 15, 18, 15, 16, 15, 15, 16, 17, 15, 17, 16, 16, 17, 17, 15, 14, 19, 16, 15, 16, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 672 160 [15, 15, 16, 15, 17, 14, 15, 16, 15, 17, 15, 18, 16, 16, 18, 16, 16, 15, 14, 17, 17, 16, 15, 15, 16, 16, 16, 18, 16, 14, 14, 16, 14, 15, 15, 18, 16, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 672 200 [16, 15, 16, 15, 17, 15, 15, 16, 16, 15, 16, 16, 16, 15, 15, 16, 15, 14, 15, 15, 17, 16, 15, 16, 16, 15, 14, 16, 15, 15, 16, 18, 17, 17, 16, 15, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 270
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 672 240 [15, 16, 17, 16, 18, 15, 20, 16, 14, 16, 18, 18, 14, 15, 15, 16, 17, 15, 22, 15, 15, 15, 16, 18, 18, 15, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 270 * 270 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 673
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 673 0 [17, 18, 17, 16, 15, 15, 15, 18, 17, 16, 15, 16, 14, 17, 15, 14, 15, 14, 16, 14, 15, 15, 15, 16, 17, 16, 15, 14, 16, 17, 15, 17, 18, 16, 15, 16, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 673 40 [15, 18, 16, 15, 16, 15, 15, 16, 14, 17, 15, 16, 17, 17, 16, 15, 15, 18, 17, 15, 18, 16, 17, 15, 19, 16, 16, 16, 17, 15, 16, 16, 17, 16, 16, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 673 80 [17, 18, 14, 15, 14, 16, 15, 15, 17, 16, 15, 16, 15, 14, 17, 14, 15, 17, 16, 14, 16, 16, 16, 17, 17, 17, 19, 13, 16, 17, 15, 15, 16, 17, 15, 19, 17, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 673 120 [15, 18, 16, 17, 14, 16, 15, 17, 18, 18, 15, 17, 14, 16, 14, 16, 18, 13, 15, 15, 15, 16, 14, 20, 16, 15, 15, 15, 16, 15, 18, 15, 17, 16, 15, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 673 160 [14, 15, 16, 15, 16, 17, 16, 16, 17, 16, 16, 14, 17, 15, 15, 17, 16, 16, 15, 16, 16, 16, 16, 17, 18, 14, 17, 19, 17, 17, 17, 17, 16, 16, 17, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 673 200 [16, 17, 14, 18, 15, 14, 16, 17, 17, 16, 16, 15, 13, 17, 16, 15, 15, 15, 15, 15, 15, 17, 15, 16, 15, 17, 16, 14, 18, 14, 17, 16, 15, 19, 18, 15, 17, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 268
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 673 240 [17, 16, 16, 17, 17, 17, 16, 16, 17, 15, 15, 15, 17, 16, 16, 15, 16, 16, 15, 15, 15, 15, 16, 14, 16, 18, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 268 * 268 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 674
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 674 0 [15, 17, 17, 17, 17, 14, 15, 16, 16, 15, 18, 16, 16, 16, 16, 23, 16, 14, 15, 18, 16, 14, 13, 15, 16, 16, 15, 15, 15, 14, 18, 16, 14, 16, 13, 15, 17, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 674 40 [15, 17, 15, 17, 15, 16, 17, 16, 15, 15, 15, 15, 14, 17, 16, 15, 19, 15, 18, 18, 17, 17, 15, 14, 18, 15, 16, 15, 15, 15, 17, 17, 16, 14, 21, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 674 80 [15, 14, 15, 16, 16, 16, 16, 16, 17, 19, 14, 16, 16, 14, 19, 15, 14, 18, 16, 14, 15, 14, 15, 17, 17, 14, 16, 14, 17, 16, 15, 15, 16, 14, 15, 18, 14, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 674 120 [14, 15, 16, 15, 17, 17, 16, 16, 15, 16, 15, 16, 17, 15, 14, 15, 16, 16, 14, 15, 16, 18, 15, 14, 14, 15, 16, 17, 15, 18, 18, 20, 16, 14, 16, 17, 14, 15, 20, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 674 160 [14, 14, 15, 15, 15, 19, 15, 15, 16, 16, 15, 14, 17, 16, 16, 16, 15, 17, 16, 16, 18, 17, 16, 18, 16, 19, 16, 16, 16, 15, 16, 15, 15, 16, 17, 17, 15, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 674 200 [14, 16, 15, 14, 15, 16, 19, 16, 14, 13, 14, 18, 16, 18, 15, 18, 15, 16, 14, 15, 16, 17, 17, 15, 14, 15, 15, 19, 15, 17, 17, 18, 17, 14, 15, 14, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 265
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 674 240 [16, 18, 17, 15, 17, 16, 17, 16, 15, 18, 15, 17, 17, 16, 15, 14, 16, 17, 16, 17, 15, 14, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 265 * 265 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 675
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 675 0 [17, 15, 18, 15, 15, 14, 16, 15, 15, 17, 14, 17, 14, 16, 16, 15, 15, 15, 16, 17, 17, 15, 17, 16, 15, 16, 17, 14, 18, 17, 16, 16, 16, 16, 15, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 675 40 [15, 15, 16, 15, 15, 17, 15, 16, 16, 15, 15, 14, 15, 16, 16, 16, 15, 17, 15, 16, 15, 14, 16, 15, 15, 17, 16, 15, 15, 19, 16, 14, 17, 15, 18, 16, 16, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 675 80 [15, 18, 19, 15, 18, 14, 14, 18, 15, 16, 17, 19, 15, 15, 14, 14, 17, 17, 15, 16, 13, 16, 16, 15, 16, 15, 16, 17, 16, 16, 17, 15, 13, 13, 15, 16, 18, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 675 120 [17, 15, 15, 20, 16, 15, 16, 15, 16, 14, 16, 17, 14, 16, 15, 17, 18, 16, 15, 16, 16, 18, 15, 16, 15, 18, 17, 15, 17, 15, 16, 17, 16, 18, 16, 15, 14, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 675 160 [16, 16, 17, 15, 15, 16, 15, 16, 16, 16, 16, 16, 16, 14, 15, 16, 14, 15, 16, 15, 15, 16, 17, 17, 17, 15, 15, 18, 15, 15, 15, 18, 15, 15, 15, 21, 16, 18, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 675 200 [14, 15, 16, 15, 16, 16, 18, 15, 16, 15, 15, 15, 17, 18, 16, 15, 15, 17, 15, 17, 16, 17, 15, 14, 14, 17, 17, 16, 16, 16, 16, 16, 16, 15, 13, 14, 17, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 263
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 675 240 [16, 15, 16, 15, 16, 16, 18, 18, 16, 15, 16, 14, 17, 17, 14, 15, 15, 17, 17, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 263 * 263 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 676
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 676 0 [17, 16, 18, 16, 16, 14, 17, 16, 17, 15, 15, 14, 15, 15, 16, 15, 15, 18, 15, 16, 15, 16, 17, 15, 16, 18, 16, 16, 15, 16, 15, 17, 15, 15, 17, 18, 18, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 676 40 [18, 16, 18, 14, 16, 17, 17, 17, 15, 15, 16, 17, 18, 16, 15, 18, 14, 15, 15, 16, 14, 14, 14, 15, 16, 15, 17, 16, 15, 18, 16, 15, 16, 15, 14, 15, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 676 80 [17, 16, 16, 15, 19, 16, 15, 15, 16, 15, 17, 16, 15, 15, 15, 17, 15, 15, 17, 15, 18, 15, 17, 16, 15, 15, 15, 19, 15, 14, 16, 15, 15, 17, 17, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 676 120 [15, 14, 14, 14, 17, 18, 15, 16, 16, 15, 15, 16, 16, 15, 18, 14, 14, 19, 15, 16, 15, 17, 15, 17, 14, 15, 16, 16, 15, 16, 14, 17, 15, 15, 16, 17, 18, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 676 160 [15, 15, 16, 16, 17, 17, 16, 16, 17, 18, 18, 15, 15, 14, 17, 19, 16, 15, 15, 17, 16, 15, 16, 14, 15, 16, 19, 17, 18, 15, 15, 15, 19, 16, 15, 15, 15, 17, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 676 200 [15, 15, 16, 15, 19, 14, 16, 16, 16, 16, 16, 15, 21, 15, 16, 15, 17, 18, 17, 15, 16, 16, 14, 18, 17, 16, 15, 16, 15, 15, 16, 15, 16, 15, 13, 18, 18, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 260
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 676 240 [14, 16, 15, 14, 16, 16, 14, 17, 16, 15, 16, 16, 15, 17, 14, 14, 15, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 260 * 260 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 677
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 677 0 [15, 15, 17, 16, 17, 14, 15, 16, 17, 17, 14, 15, 16, 15, 18, 15, 16, 16, 17, 16, 15, 14, 16, 15, 15, 16, 17, 16, 16, 16, 15, 17, 15, 15, 16, 17, 16, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 677 40 [15, 16, 15, 16, 16, 16, 15, 15, 15, 16, 15, 15, 16, 18, 14, 15, 17, 14, 15, 17, 16, 16, 16, 15, 15, 15, 15, 16, 16, 15, 16, 16, 14, 16, 18, 15, 17, 15, 14, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 677 80 [16, 18, 14, 14, 17, 15, 15, 17, 17, 16, 15, 15, 15, 15, 16, 18, 16, 14, 16, 16, 16, 15, 15, 16, 16, 14, 15, 14, 16, 17, 16, 15, 15, 16, 16, 15, 19, 16, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 677 120 [16, 16, 17, 16, 15, 14, 16, 15, 18, 15, 17, 15, 15, 15, 15, 16, 15, 15, 16, 16, 16, 16, 16, 17, 15, 15, 16, 16, 17, 17, 17, 15, 17, 16, 15, 17, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 677 160 [16, 15, 17, 16, 15, 18, 16, 16, 17, 15, 15, 15, 15, 15, 19, 22, 14, 16, 15, 16, 15, 15, 16, 15, 14, 15, 15, 15, 19, 19, 15, 16, 16, 17, 15, 16, 15, 20, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 677 200 [15, 15, 15, 16, 15, 14, 15, 17, 18, 18, 15, 16, 16, 17, 15, 14, 18, 16, 18, 17, 17, 20, 17, 15, 18, 14, 16, 15, 17, 15, 16, 16, 15, 16, 17, 16, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 257
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 677 240 [18, 17, 17, 16, 14, 15, 16, 15, 17, 16, 15, 15, 19, 17, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 257 * 257 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 678
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 678 0 [19, 15, 15, 16, 16, 14, 15, 17, 15, 15, 15, 15, 15, 17, 16, 16, 19, 15, 15, 17, 21, 16, 15, 16, 15, 17, 14, 17, 15, 16, 18, 15, 15, 15, 15, 16, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 678 40 [16, 17, 15, 16, 16, 19, 17, 16, 15, 15, 15, 15, 15, 15, 18, 18, 19, 15, 15, 15, 16, 15, 17, 16, 20, 15, 20, 15, 16, 14, 15, 15, 14, 15, 20, 16, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 678 80 [20, 18, 15, 16, 15, 16, 15, 15, 15, 16, 15, 16, 20, 15, 14, 16, 15, 17, 15, 14, 15, 16, 15, 16, 16, 14, 17, 16, 16, 15, 15, 15, 15, 16, 15, 19, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 678 120 [16, 17, 15, 16, 16, 18, 15, 16, 15, 16, 16, 15, 18, 17, 15, 17, 16, 17, 17, 18, 15, 15, 16, 15, 16, 14, 22, 16, 15, 15, 14, 15, 16, 16, 16, 17, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 678 160 [15, 16, 17, 17, 15, 14, 15, 16, 15, 15, 17, 16, 16, 15, 16, 15, 18, 16, 16, 16, 16, 16, 16, 13, 16, 15, 16, 14, 15, 17, 18, 16, 15, 15, 16, 18, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 678 200 [16, 18, 15, 16, 16, 15, 14, 18, 15, 15, 16, 15, 16, 16, 19, 15, 15, 16, 16, 20, 15, 14, 17, 16, 17, 18, 14, 15, 15, 18, 16, 16, 18, 15, 17, 17, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 255
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 678 240 [17, 17, 17, 16, 14, 16, 17, 15, 16, 15, 16, 17, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 255 * 255 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 679
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 679 0 [15, 17, 17, 17, 16, 20, 16, 15, 18, 16, 16, 14, 17, 15, 14, 16, 15, 15, 15, 15, 16, 15, 16, 15, 16, 16, 16, 15, 15, 15, 15, 16, 15, 16, 14, 17, 16, 15, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 679 40 [15, 16, 15, 17, 16, 16, 16, 15, 18, 17, 17, 15, 19, 15, 15, 15, 17, 16, 17, 15, 16, 16, 15, 15, 17, 17, 16, 18, 15, 14, 17, 15, 17, 16, 16, 15, 15, 18, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 679 80 [17, 15, 16, 15, 15, 17, 16, 15, 15, 15, 15, 15, 17, 14, 15, 16, 16, 15, 16, 14, 16, 17, 15, 20, 17, 15, 14, 14, 19, 16, 15, 17, 15, 15, 16, 17, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 679 120 [18, 15, 15, 16, 17, 16, 18, 17, 15, 14, 17, 17, 14, 15, 17, 16, 16, 15, 16, 14, 16, 16, 19, 16, 14, 14, 16, 17, 14, 17, 15, 16, 16, 15, 15, 13, 16, 14, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 679 160 [17, 15, 15, 16, 16, 16, 17, 14, 13, 16, 15, 14, 16, 15, 16, 14, 15, 17, 15, 16, 16, 22, 15, 13, 16, 18, 17, 17, 16, 15, 19, 16, 15, 17, 17, 17, 17, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 679 200 [14, 16, 14, 14, 15, 15, 18, 16, 16, 15, 15, 15, 14, 16, 15, 18, 18, 13, 15, 16, 21, 15, 16, 15, 16, 15, 18, 16, 15, 14, 17, 19, 15, 15, 16, 19, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 252
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 679 240 [16, 15, 16, 16, 15, 16, 20, 15, 19, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 252 * 252 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 680
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 680 0 [16, 15, 16, 15, 15, 17, 15, 15, 16, 16, 16, 15, 15, 17, 16, 16, 18, 15, 15, 14, 18, 15, 14, 16, 15, 15, 17, 15, 15, 16, 16, 15, 16, 17, 15, 14, 17, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 680 40 [14, 18, 17, 16, 17, 15, 16, 16, 21, 15, 15, 15, 16, 15, 16, 17, 18, 16, 15, 17, 19, 17, 15, 17, 15, 18, 17, 14, 15, 16, 15, 16, 14, 17, 16, 14, 17, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 680 80 [17, 17, 15, 14, 15, 16, 16, 15, 14, 19, 18, 15, 15, 16, 14, 15, 14, 14, 16, 16, 16, 17, 21, 15, 14, 17, 16, 17, 17, 15, 17, 18, 15, 17, 16, 14, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 680 120 [16, 15, 16, 17, 15, 16, 14, 16, 15, 16, 17, 16, 19, 14, 16, 17, 15, 14, 17, 14, 15, 14, 15, 15, 14, 20, 16, 16, 16, 16, 18, 16, 16, 15, 17, 15, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 680 160 [17, 15, 14, 16, 14, 16, 17, 16, 15, 16, 16, 13, 15, 16, 17, 19, 15, 17, 16, 17, 16, 17, 14, 15, 16, 18, 17, 14, 17, 15, 15, 16, 16, 15, 16, 15, 15, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 680 200 [17, 16, 14, 15, 14, 15, 17, 17, 15, 16, 18, 15, 17, 14, 14, 16, 17, 15, 15, 16, 16, 17, 13, 16, 17, 14, 15, 15, 14, 15, 16, 16, 16, 15, 17, 14, 16, 14, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 249
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 680 240 [14, 14, 16, 17, 17, 16, 21, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 249 * 249 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 681
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 681 0 [19, 16, 16, 16, 14, 15, 16, 15, 16, 19, 14, 16, 21, 16, 16, 15, 16, 16, 16, 14, 15, 15, 15, 16, 17, 17, 15, 15, 16, 14, 17, 15, 14, 15, 17, 17, 16, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 681 40 [15, 15, 17, 18, 15, 18, 15, 18, 16, 16, 15, 15, 18, 16, 14, 20, 18, 14, 15, 15, 15, 17, 16, 14, 16, 15, 14, 16, 19, 16, 15, 15, 15, 17, 16, 15, 15, 19, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 681 80 [15, 17, 16, 15, 14, 14, 15, 16, 16, 14, 15, 18, 14, 17, 17, 15, 16, 15, 17, 16, 15, 16, 18, 14, 16, 17, 15, 17, 14, 15, 16, 16, 15, 15, 15, 16, 15, 15, 13, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 681 120 [14, 16, 15, 15, 15, 16, 17, 15, 17, 15, 14, 17, 15, 16, 16, 17, 17, 16, 20, 15, 18, 15, 15, 16, 14, 15, 16, 15, 16, 18, 16, 16, 18, 15, 17, 15, 17, 15, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 681 160 [17, 17, 16, 14, 16, 18, 18, 17, 15, 16, 17, 16, 16, 16, 15, 16, 15, 15, 14, 15, 17, 16, 16, 14, 16, 16, 18, 13, 15, 16, 18, 18, 17, 18, 15, 17, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 681 200 [15, 17, 14, 15, 16, 18, 15, 16, 16, 18, 17, 16, 14, 15, 17, 14, 14, 16, 16, 16, 14, 16, 15, 17, 17, 16, 15, 18, 16, 14, 17, 17, 15, 15, 17, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 247
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 681 240 [15, 16, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 247 * 247 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
