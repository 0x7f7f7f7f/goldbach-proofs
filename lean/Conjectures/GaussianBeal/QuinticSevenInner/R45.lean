import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL45 : List Nat := [652, 653, 654, 655, 656, 657, 658, 659, 660, 661, 662, 663, 664, 665]

set_option maxHeartbeats 0 in
theorem rowsOK45 : ∀ t ∈ rowsL45, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 652
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 652 0 [14, 16, 15, 15, 17, 17, 15, 17, 15, 15, 17, 15, 14, 15, 18, 15, 14, 15, 15, 14, 16, 19, 15, 15, 14, 14, 15, 16, 17, 15, 15, 14, 16, 16, 15, 16, 15, 19, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 652 40 [17, 17, 14, 14, 17, 15, 15, 20, 15, 16, 16, 15, 14, 16, 19, 18, 15, 16, 15, 15, 15, 15, 17, 15, 19, 17, 15, 16, 15, 17, 17, 15, 15, 15, 15, 18, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 652 80 [14, 16, 17, 16, 19, 16, 15, 17, 15, 14, 15, 16, 14, 16, 15, 15, 17, 16, 15, 17, 16, 16, 15, 16, 16, 17, 16, 14, 15, 15, 15, 16, 14, 16, 17, 17, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 652 120 [17, 14, 15, 17, 15, 16, 17, 15, 14, 17, 15, 14, 16, 16, 15, 16, 16, 16, 16, 18, 18, 17, 15, 16, 14, 16, 15, 16, 17, 15, 16, 15, 13, 14, 15, 14, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 652 160 [16, 16, 15, 16, 13, 15, 16, 16, 15, 15, 18, 17, 14, 15, 15, 16, 15, 15, 18, 16, 17, 15, 17, 15, 15, 16, 16, 17, 16, 15, 16, 17, 14, 15, 16, 16, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 652 200 [16, 15, 14, 17, 15, 15, 15, 16, 16, 19, 16, 15, 16, 19, 15, 17, 14, 15, 16, 16, 16, 18, 18, 16, 16, 14, 14, 21, 16, 17, 15, 17, 14, 17, 15, 15, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 652 240 [18, 16, 17, 19, 16, 14, 16, 18, 17, 16, 17, 15, 19, 18, 16, 14, 17, 17, 15, 15, 15, 18, 14, 16, 16, 15, 15, 17, 17, 14, 16, 15, 16, 17, 15, 14, 16, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 315
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 652 280 [16, 16, 16, 15, 16, 16, 15, 14, 16, 15, 15, 16, 17, 16, 16, 15, 16, 15, 15, 21, 17, 17, 17, 15, 17, 15, 16, 16, 16, 16, 19, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 315 * 315 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 653
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 653 0 [16, 17, 17, 16, 16, 15, 16, 15, 16, 15, 15, 14, 14, 17, 16, 16, 16, 18, 16, 15, 14, 15, 14, 15, 16, 16, 17, 15, 16, 15, 16, 14, 15, 18, 15, 17, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 653 40 [17, 18, 16, 15, 16, 16, 18, 18, 16, 17, 13, 15, 16, 16, 15, 17, 14, 14, 17, 18, 16, 16, 17, 17, 16, 15, 15, 18, 14, 15, 15, 16, 14, 17, 15, 16, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 653 80 [15, 15, 16, 17, 21, 16, 15, 15, 20, 16, 15, 14, 16, 15, 17, 17, 15, 15, 17, 16, 16, 20, 14, 15, 15, 17, 18, 17, 16, 16, 14, 14, 15, 15, 17, 15, 17, 13, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 653 120 [15, 15, 16, 18, 16, 16, 16, 15, 16, 15, 15, 17, 16, 15, 16, 15, 16, 16, 16, 15, 19, 15, 15, 15, 17, 16, 15, 19, 15, 17, 16, 16, 16, 16, 15, 16, 15, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 653 160 [17, 14, 17, 15, 15, 17, 15, 18, 15, 16, 16, 18, 16, 16, 16, 16, 16, 16, 15, 16, 16, 16, 17, 16, 16, 15, 15, 15, 17, 16, 16, 16, 17, 16, 16, 18, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 653 200 [17, 16, 15, 14, 15, 16, 16, 17, 16, 14, 18, 19, 16, 15, 16, 16, 16, 16, 15, 16, 18, 15, 18, 15, 15, 14, 16, 15, 18, 16, 15, 15, 14, 15, 16, 15, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 653 240 [15, 15, 14, 15, 16, 15, 14, 16, 16, 15, 18, 15, 14, 14, 17, 15, 15, 20, 15, 15, 16, 19, 17, 14, 15, 16, 14, 15, 16, 14, 14, 17, 16, 16, 15, 14, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 313
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 653 280 [15, 17, 16, 15, 16, 15, 14, 15, 17, 17, 18, 20, 16, 16, 17, 15, 15, 15, 16, 14, 16, 15, 15, 17, 16, 15, 15, 15, 16, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 313 * 313 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 654
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 654 0 [14, 15, 16, 14, 16, 15, 16, 15, 18, 15, 16, 20, 15, 16, 16, 16, 16, 17, 18, 17, 14, 16, 15, 15, 18, 16, 15, 17, 16, 18, 18, 15, 17, 15, 16, 17, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 654 40 [15, 17, 17, 16, 17, 17, 15, 15, 16, 17, 15, 15, 15, 16, 16, 18, 18, 15, 15, 16, 15, 15, 18, 14, 15, 13, 18, 15, 15, 17, 15, 16, 17, 18, 16, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 654 80 [16, 15, 15, 16, 14, 17, 17, 16, 16, 18, 16, 14, 16, 17, 16, 16, 18, 17, 15, 16, 17, 15, 14, 17, 15, 16, 15, 16, 15, 16, 14, 14, 17, 17, 17, 14, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 654 120 [16, 15, 16, 16, 15, 13, 15, 18, 16, 16, 17, 18, 14, 15, 16, 15, 17, 17, 16, 15, 15, 15, 15, 15, 15, 14, 17, 16, 15, 19, 18, 17, 14, 17, 17, 15, 18, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 654 160 [16, 15, 15, 15, 16, 17, 16, 16, 14, 16, 18, 14, 15, 17, 14, 16, 17, 17, 17, 16, 15, 15, 17, 16, 18, 17, 13, 16, 16, 14, 15, 14, 17, 14, 14, 14, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 654 200 [15, 15, 18, 15, 17, 15, 18, 17, 15, 15, 20, 16, 16, 16, 17, 16, 15, 17, 16, 16, 15, 14, 15, 15, 17, 15, 16, 16, 15, 16, 14, 15, 17, 15, 15, 16, 14, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 654 240 [17, 18, 16, 16, 16, 16, 16, 15, 15, 14, 18, 16, 14, 16, 16, 14, 18, 15, 17, 17, 14, 16, 15, 15, 13, 15, 16, 16, 17, 16, 16, 17, 15, 15, 14, 15, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 311
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 654 280 [16, 14, 16, 18, 16, 15, 17, 15, 18, 17, 14, 15, 16, 18, 16, 15, 15, 16, 16, 18, 16, 15, 15, 14, 16, 15, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 311 * 311 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 655
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 655 0 [15, 17, 15, 15, 16, 18, 16, 17, 16, 15, 15, 15, 14, 14, 15, 17, 15, 15, 15, 15, 17, 17, 17, 16, 16, 15, 17, 15, 15, 15, 16, 16, 18, 15, 15, 18, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 655 40 [16, 15, 18, 16, 17, 16, 15, 16, 13, 17, 15, 21, 16, 16, 14, 16, 16, 17, 15, 15, 17, 14, 16, 16, 14, 16, 15, 18, 16, 15, 15, 15, 16, 16, 17, 15, 17, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 655 80 [15, 15, 17, 17, 17, 16, 17, 15, 15, 16, 15, 17, 15, 19, 15, 17, 15, 15, 15, 16, 16, 16, 14, 16, 19, 18, 16, 16, 14, 14, 15, 16, 15, 15, 15, 17, 16, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 655 120 [16, 14, 16, 15, 15, 15, 17, 16, 15, 15, 15, 14, 14, 16, 15, 15, 16, 15, 18, 18, 15, 15, 18, 15, 17, 15, 16, 16, 16, 14, 17, 16, 20, 15, 17, 16, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 655 160 [16, 17, 17, 15, 15, 16, 15, 15, 15, 17, 15, 15, 17, 14, 15, 16, 16, 20, 16, 15, 15, 17, 16, 13, 14, 15, 15, 15, 18, 17, 15, 16, 14, 15, 15, 16, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 655 200 [17, 17, 14, 18, 15, 17, 15, 16, 17, 15, 16, 15, 19, 16, 21, 16, 18, 17, 16, 16, 16, 18, 16, 15, 15, 15, 15, 16, 16, 17, 17, 17, 16, 16, 14, 18, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 655 240 [15, 16, 17, 14, 12, 15, 16, 14, 17, 15, 15, 15, 15, 15, 16, 15, 17, 16, 15, 16, 16, 18, 16, 16, 17, 16, 19, 16, 15, 18, 16, 17, 16, 18, 19, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 309
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 655 280 [16, 15, 16, 17, 16, 15, 15, 15, 16, 17, 18, 14, 15, 15, 19, 16, 17, 15, 20, 16, 16, 15, 18, 16, 15, 15, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 309 * 309 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 656
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 656 0 [15, 17, 15, 16, 15, 16, 15, 17, 15, 17, 18, 15, 15, 18, 17, 15, 16, 15, 19, 15, 15, 15, 15, 16, 17, 16, 14, 16, 15, 15, 15, 14, 15, 15, 17, 16, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 656 40 [16, 18, 15, 17, 17, 14, 16, 17, 16, 16, 18, 18, 15, 15, 17, 14, 17, 15, 16, 18, 17, 17, 14, 17, 18, 17, 16, 17, 16, 15, 16, 16, 16, 17, 23, 15, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 656 80 [14, 16, 15, 16, 14, 14, 17, 16, 14, 15, 15, 19, 18, 17, 15, 16, 14, 22, 16, 15, 15, 15, 14, 15, 18, 17, 15, 16, 18, 16, 16, 14, 14, 18, 15, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 656 120 [14, 16, 16, 16, 14, 16, 15, 16, 18, 15, 16, 18, 17, 16, 15, 17, 17, 15, 16, 15, 17, 15, 18, 15, 15, 16, 14, 15, 15, 17, 14, 17, 17, 17, 14, 17, 14, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 656 160 [17, 16, 15, 17, 15, 17, 14, 15, 19, 17, 16, 16, 15, 14, 18, 15, 16, 16, 16, 17, 16, 15, 15, 15, 17, 15, 15, 18, 17, 17, 15, 17, 16, 15, 15, 15, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 656 200 [14, 15, 14, 16, 16, 16, 15, 17, 14, 15, 17, 15, 18, 16, 15, 15, 15, 15, 16, 16, 17, 14, 16, 17, 17, 14, 17, 15, 15, 15, 15, 18, 17, 15, 15, 16, 14, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 656 240 [17, 18, 16, 15, 15, 15, 15, 16, 15, 16, 14, 17, 14, 16, 15, 17, 16, 15, 15, 15, 15, 16, 15, 15, 16, 17, 14, 15, 16, 16, 15, 20, 18, 16, 15, 16, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 307
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 656 280 [15, 16, 16, 16, 17, 15, 16, 17, 16, 15, 16, 15, 15, 15, 16, 15, 17, 17, 17, 15, 16, 18, 17, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 307 * 307 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 657
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 657 0 [15, 17, 21, 16, 15, 17, 16, 16, 17, 16, 14, 16, 16, 15, 18, 16, 17, 19, 16, 16, 15, 15, 14, 15, 15, 14, 16, 16, 15, 17, 16, 15, 16, 16, 15, 17, 15, 15, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 657 40 [15, 17, 15, 16, 15, 15, 15, 18, 14, 14, 17, 16, 15, 16, 15, 17, 16, 17, 16, 15, 18, 17, 16, 15, 14, 19, 15, 17, 15, 17, 15, 16, 16, 14, 15, 18, 16, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 657 80 [21, 16, 16, 14, 14, 18, 16, 16, 16, 16, 17, 15, 16, 15, 14, 16, 16, 15, 15, 15, 19, 15, 17, 14, 18, 15, 14, 15, 18, 14, 15, 18, 15, 16, 16, 16, 19, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 657 120 [18, 16, 17, 16, 16, 16, 16, 15, 16, 17, 16, 16, 14, 16, 14, 15, 18, 14, 15, 15, 19, 16, 16, 16, 13, 15, 14, 16, 14, 14, 15, 19, 14, 15, 15, 15, 16, 18, 13, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 657 160 [15, 15, 14, 18, 16, 17, 18, 14, 16, 18, 17, 16, 16, 16, 15, 20, 17, 17, 17, 18, 15, 15, 20, 15, 17, 16, 15, 19, 16, 16, 18, 15, 15, 16, 17, 14, 14, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 657 200 [17, 15, 17, 16, 15, 16, 15, 15, 15, 16, 17, 15, 15, 15, 14, 15, 16, 16, 15, 15, 14, 16, 14, 14, 17, 17, 16, 16, 14, 16, 17, 16, 15, 17, 18, 19, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 657 240 [18, 16, 18, 15, 15, 16, 16, 15, 17, 16, 14, 17, 15, 14, 16, 17, 15, 16, 16, 17, 15, 14, 15, 16, 15, 14, 16, 17, 14, 13, 15, 15, 17, 17, 15, 15, 17, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 305
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 657 280 [16, 14, 16, 14, 14, 17, 18, 15, 15, 14, 16, 15, 15, 14, 16, 16, 16, 19, 19, 16, 17, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 305 * 305 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 658
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 658 0 [16, 15, 17, 15, 20, 15, 15, 15, 16, 16, 15, 16, 16, 15, 14, 16, 15, 17, 16, 16, 15, 15, 15, 15, 17, 14, 15, 15, 16, 14, 16, 16, 15, 14, 15, 16, 16, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 658 40 [17, 14, 16, 16, 15, 18, 15, 15, 19, 17, 15, 17, 15, 16, 16, 15, 16, 14, 15, 15, 17, 18, 17, 15, 16, 16, 14, 17, 18, 15, 15, 17, 18, 16, 17, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 658 80 [16, 15, 15, 16, 14, 15, 16, 15, 15, 15, 15, 15, 17, 15, 15, 18, 15, 15, 15, 17, 15, 16, 17, 16, 17, 16, 14, 16, 15, 15, 17, 16, 17, 15, 15, 15, 17, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 658 120 [15, 15, 16, 17, 15, 15, 17, 14, 15, 15, 16, 16, 16, 17, 16, 17, 14, 15, 15, 15, 16, 15, 14, 16, 17, 16, 15, 16, 15, 14, 17, 16, 16, 15, 15, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 658 160 [14, 18, 16, 15, 17, 15, 14, 14, 17, 14, 17, 19, 18, 15, 15, 16, 16, 16, 13, 15, 16, 15, 15, 16, 17, 14, 15, 16, 13, 15, 19, 16, 15, 15, 15, 17, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 658 200 [15, 14, 15, 16, 14, 16, 14, 16, 15, 16, 15, 18, 15, 18, 16, 15, 15, 17, 16, 17, 14, 14, 17, 18, 15, 16, 17, 17, 14, 17, 16, 15, 16, 15, 15, 16, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 658 240 [15, 15, 17, 16, 17, 17, 15, 16, 17, 13, 15, 15, 17, 18, 17, 14, 16, 15, 14, 17, 15, 17, 17, 16, 15, 14, 16, 17, 16, 18, 16, 15, 15, 16, 15, 18, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 303
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 658 280 [17, 14, 19, 15, 17, 17, 16, 16, 17, 15, 17, 15, 15, 19, 14, 17, 15, 16, 15, 17, 19, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 303 * 303 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 659
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 659 0 [18, 16, 16, 15, 16, 16, 17, 17, 15, 14, 15, 15, 16, 16, 16, 16, 15, 14, 15, 17, 15, 16, 15, 16, 15, 17, 16, 16, 20, 14, 16, 18, 15, 18, 16, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 659 40 [15, 17, 15, 17, 14, 14, 14, 16, 18, 17, 17, 17, 17, 15, 15, 14, 16, 16, 14, 15, 17, 17, 18, 15, 22, 15, 15, 16, 14, 16, 17, 15, 17, 16, 20, 14, 17, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 659 80 [17, 17, 16, 17, 17, 16, 14, 19, 15, 15, 16, 16, 16, 15, 19, 14, 15, 15, 15, 16, 16, 16, 15, 17, 16, 14, 15, 18, 15, 16, 15, 17, 14, 14, 17, 15, 14, 14, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 659 120 [14, 15, 14, 17, 15, 14, 18, 16, 14, 15, 16, 15, 17, 16, 15, 16, 16, 16, 16, 14, 16, 16, 17, 16, 15, 17, 17, 17, 17, 14, 16, 15, 15, 15, 18, 20, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 659 160 [18, 16, 19, 18, 18, 15, 15, 16, 20, 14, 16, 15, 17, 16, 16, 17, 14, 16, 17, 18, 17, 15, 15, 16, 17, 14, 16, 16, 16, 14, 15, 15, 15, 15, 16, 15, 17, 14, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 659 200 [16, 17, 18, 15, 16, 15, 16, 16, 16, 18, 15, 18, 14, 18, 15, 15, 16, 16, 17, 19, 15, 16, 17, 14, 16, 19, 15, 14, 18, 16, 15, 14, 18, 16, 14, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 659 240 [15, 16, 14, 18, 15, 16, 14, 16, 18, 14, 13, 16, 16, 14, 17, 17, 15, 17, 14, 17, 17, 16, 17, 16, 16, 18, 17, 20, 16, 16, 16, 15, 18, 16, 16, 17, 17, 16, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 301
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 659 280 [16, 17, 19, 17, 15, 16, 17, 16, 16, 16, 18, 15, 16, 16, 20, 15, 16, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 301 * 301 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 660
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 660 0 [14, 15, 15, 15, 18, 15, 15, 15, 18, 16, 17, 17, 15, 17, 16, 17, 17, 16, 16, 17, 15, 15, 15, 14, 16, 16, 15, 15, 17, 17, 16, 16, 20, 17, 16, 17, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 660 40 [14, 15, 15, 15, 15, 15, 18, 16, 15, 15, 16, 17, 14, 17, 14, 14, 15, 15, 15, 15, 17, 14, 20, 15, 15, 15, 17, 16, 15, 15, 16, 17, 14, 17, 14, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 660 80 [16, 15, 14, 16, 15, 17, 16, 15, 15, 15, 17, 17, 17, 15, 15, 15, 17, 16, 17, 17, 16, 18, 15, 16, 15, 15, 16, 16, 15, 17, 16, 17, 15, 15, 16, 19, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 660 120 [16, 16, 15, 15, 16, 15, 16, 15, 14, 15, 15, 15, 17, 15, 17, 15, 16, 16, 14, 14, 16, 17, 16, 17, 15, 15, 16, 15, 15, 18, 15, 16, 16, 20, 19, 17, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 660 160 [15, 15, 14, 17, 16, 14, 15, 18, 15, 15, 15, 15, 15, 15, 15, 18, 15, 16, 17, 15, 15, 17, 16, 15, 16, 15, 15, 15, 14, 14, 16, 14, 14, 15, 17, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 660 200 [15, 17, 14, 15, 15, 17, 15, 15, 14, 17, 16, 16, 17, 17, 17, 17, 16, 16, 18, 16, 16, 15, 15, 14, 16, 18, 16, 18, 17, 15, 15, 15, 16, 16, 17, 15, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 660 240 [16, 15, 17, 15, 16, 15, 15, 14, 16, 14, 14, 14, 16, 15, 17, 15, 16, 15, 16, 15, 18, 16, 17, 16, 17, 15, 16, 16, 15, 15, 17, 15, 17, 16, 15, 19, 16, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 298
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 660 280 [16, 16, 16, 16, 15, 16, 16, 14, 15, 16, 16, 16, 16, 15, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 298 * 298 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 661
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 661 0 [17, 16, 18, 16, 15, 16, 17, 15, 15, 15, 18, 15, 17, 15, 17, 17, 16, 18, 15, 15, 16, 18, 15, 16, 15, 16, 19, 18, 16, 16, 17, 15, 15, 16, 15, 19, 17, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 661 40 [17, 18, 17, 16, 18, 15, 15, 14, 18, 15, 15, 15, 15, 15, 16, 15, 15, 15, 16, 17, 15, 16, 16, 16, 17, 15, 16, 15, 15, 14, 16, 17, 17, 17, 16, 17, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 661 80 [15, 16, 17, 17, 15, 16, 16, 15, 17, 15, 15, 17, 15, 15, 16, 15, 17, 15, 17, 14, 15, 16, 15, 15, 17, 14, 14, 15, 14, 16, 14, 16, 17, 16, 17, 17, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 661 120 [16, 16, 15, 16, 15, 17, 13, 14, 18, 16, 14, 18, 16, 14, 16, 18, 18, 15, 15, 14, 16, 15, 15, 16, 15, 14, 16, 16, 19, 18, 16, 16, 15, 17, 14, 16, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 661 160 [18, 15, 19, 16, 15, 16, 15, 15, 14, 15, 16, 15, 16, 16, 16, 17, 17, 16, 16, 15, 16, 16, 17, 17, 16, 16, 15, 15, 14, 20, 14, 15, 17, 19, 16, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 661 200 [16, 15, 18, 15, 18, 17, 17, 16, 17, 16, 16, 15, 16, 17, 15, 19, 16, 18, 16, 16, 17, 15, 18, 16, 15, 15, 15, 16, 15, 17, 16, 15, 15, 16, 16, 17, 14, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 661 240 [14, 17, 15, 16, 15, 16, 17, 17, 14, 14, 15, 15, 13, 16, 15, 16, 14, 16, 15, 15, 16, 14, 16, 15, 17, 16, 14, 14, 16, 17, 15, 16, 15, 14, 15, 15, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 296
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 661 280 [16, 16, 15, 14, 16, 17, 14, 16, 14, 16, 16, 15, 15, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 296 * 296 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 662
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 662 0 [16, 17, 15, 15, 15, 17, 16, 16, 15, 18, 16, 15, 17, 17, 15, 17, 14, 14, 20, 16, 17, 16, 17, 16, 16, 17, 17, 17, 18, 16, 15, 15, 17, 15, 14, 16, 18, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 662 40 [14, 17, 14, 16, 15, 15, 20, 15, 18, 15, 15, 16, 15, 17, 17, 15, 17, 18, 15, 16, 16, 17, 14, 16, 16, 14, 18, 15, 15, 16, 18, 16, 15, 17, 15, 16, 14, 14, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 662 80 [16, 15, 16, 15, 19, 17, 16, 16, 15, 16, 16, 14, 14, 17, 16, 15, 14, 16, 15, 17, 16, 14, 18, 14, 14, 15, 14, 17, 17, 17, 16, 16, 16, 16, 16, 16, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 662 120 [18, 15, 16, 14, 16, 15, 15, 19, 15, 16, 18, 17, 16, 15, 16, 18, 16, 16, 15, 17, 15, 15, 16, 15, 16, 16, 15, 18, 15, 14, 16, 16, 17, 15, 17, 14, 15, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 662 160 [17, 16, 15, 17, 17, 16, 15, 15, 15, 15, 16, 16, 15, 16, 16, 16, 18, 15, 16, 17, 14, 17, 15, 17, 15, 15, 14, 16, 15, 17, 16, 18, 15, 18, 15, 16, 18, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 662 200 [17, 14, 17, 15, 15, 13, 15, 17, 17, 15, 15, 15, 17, 15, 14, 15, 15, 19, 15, 15, 15, 18, 19, 15, 15, 14, 15, 16, 15, 16, 19, 16, 14, 16, 16, 18, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 662 240 [15, 16, 16, 16, 16, 14, 15, 14, 16, 16, 15, 16, 16, 17, 17, 17, 14, 16, 16, 16, 15, 16, 15, 16, 16, 15, 14, 15, 15, 16, 16, 16, 16, 16, 14, 15, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 294
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 662 280 [17, 16, 18, 14, 14, 18, 14, 19, 15, 14, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 294 * 294 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 663
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 663 0 [17, 17, 16, 16, 17, 15, 15, 15, 15, 17, 15, 15, 16, 16, 15, 14, 16, 15, 15, 17, 15, 16, 17, 14, 19, 18, 16, 15, 17, 17, 16, 16, 15, 19, 15, 15, 18, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 663 40 [16, 15, 16, 16, 14, 16, 16, 18, 16, 16, 15, 15, 16, 19, 16, 17, 18, 16, 16, 19, 15, 15, 18, 18, 16, 15, 16, 16, 15, 16, 15, 14, 16, 17, 15, 15, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 663 80 [15, 15, 17, 16, 18, 14, 15, 14, 16, 17, 15, 17, 15, 16, 16, 14, 17, 16, 15, 16, 15, 17, 15, 15, 16, 15, 16, 14, 16, 15, 16, 15, 15, 17, 18, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 663 120 [18, 15, 17, 19, 18, 15, 17, 15, 15, 15, 15, 16, 14, 16, 15, 17, 16, 16, 16, 15, 16, 15, 16, 17, 15, 16, 16, 19, 16, 15, 15, 16, 14, 15, 16, 14, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 663 160 [15, 14, 17, 20, 17, 15, 14, 16, 14, 16, 15, 18, 17, 16, 19, 16, 15, 15, 16, 19, 16, 16, 18, 14, 16, 16, 15, 16, 14, 16, 16, 14, 17, 15, 17, 17, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 663 200 [16, 15, 16, 16, 16, 15, 15, 15, 17, 16, 15, 16, 17, 16, 16, 15, 14, 15, 14, 17, 18, 15, 15, 16, 15, 15, 16, 14, 16, 15, 16, 16, 16, 17, 15, 16, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 663 240 [18, 17, 18, 19, 17, 18, 16, 17, 15, 16, 16, 16, 14, 18, 16, 14, 16, 16, 16, 15, 16, 16, 15, 18, 15, 15, 17, 16, 15, 16, 18, 15, 15, 15, 15, 14, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 292
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 663 280 [20, 15, 15, 16, 16, 15, 15, 15, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 292 * 292 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 664
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 664 0 [17, 16, 15, 14, 14, 15, 15, 17, 16, 15, 16, 14, 16, 15, 16, 16, 16, 15, 17, 15, 16, 16, 14, 16, 16, 16, 14, 16, 17, 16, 16, 16, 15, 15, 16, 14, 18, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 664 40 [14, 16, 16, 16, 15, 17, 15, 18, 15, 15, 16, 14, 14, 16, 17, 17, 15, 15, 14, 16, 16, 13, 16, 16, 15, 15, 20, 16, 18, 17, 15, 15, 14, 16, 17, 17, 19, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 664 80 [16, 16, 15, 15, 17, 15, 16, 17, 15, 15, 15, 16, 17, 15, 13, 17, 14, 15, 15, 17, 15, 14, 16, 14, 15, 16, 17, 15, 17, 19, 15, 17, 15, 17, 16, 15, 18, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 664 120 [18, 16, 14, 16, 15, 15, 16, 19, 14, 17, 17, 15, 15, 16, 17, 17, 16, 18, 15, 16, 14, 16, 18, 18, 17, 16, 17, 17, 19, 15, 14, 17, 17, 17, 15, 16, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 664 160 [15, 15, 14, 16, 14, 15, 17, 18, 19, 22, 17, 15, 15, 15, 16, 15, 19, 15, 15, 16, 15, 17, 17, 16, 17, 18, 16, 14, 17, 15, 17, 15, 17, 15, 14, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 664 200 [15, 17, 16, 15, 15, 16, 16, 17, 16, 19, 20, 15, 15, 17, 16, 18, 14, 18, 17, 17, 16, 14, 16, 16, 16, 15, 15, 17, 16, 15, 15, 18, 16, 16, 17, 17, 15, 16, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 664 240 [15, 15, 16, 15, 14, 16, 16, 17, 17, 16, 14, 16, 15, 19, 14, 16, 15, 16, 16, 16, 16, 16, 18, 18, 17, 14, 15, 16, 19, 16, 18, 15, 14, 15, 15, 15, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 289
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 664 280 [16, 16, 17, 15, 14, 15, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 289 * 289 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 665
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 665 0 [15, 17, 16, 16, 19, 15, 17, 15, 17, 14, 18, 14, 15, 17, 16, 16, 16, 15, 20, 17, 18, 14, 16, 18, 17, 16, 16, 16, 17, 16, 17, 17, 15, 20, 17, 17, 17, 21, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 665 40 [15, 20, 16, 16, 16, 15, 16, 17, 14, 15, 15, 18, 15, 17, 14, 16, 14, 16, 14, 15, 14, 18, 13, 19, 16, 15, 14, 15, 16, 16, 15, 16, 14, 15, 17, 14, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 665 80 [15, 18, 13, 15, 16, 15, 16, 16, 17, 16, 17, 16, 16, 16, 17, 16, 15, 18, 17, 17, 16, 19, 15, 16, 17, 14, 16, 17, 16, 15, 14, 14, 16, 16, 19, 14, 15, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 665 120 [19, 18, 16, 15, 15, 15, 15, 18, 15, 16, 16, 18, 16, 15, 18, 17, 16, 17, 16, 17, 15, 16, 16, 15, 14, 15, 15, 15, 21, 15, 16, 16, 15, 17, 15, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 665 160 [17, 14, 15, 18, 15, 17, 21, 15, 14, 14, 17, 15, 15, 15, 16, 17, 15, 15, 16, 14, 16, 17, 16, 17, 16, 18, 14, 17, 15, 17, 16, 15, 15, 16, 14, 15, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 665 200 [14, 17, 16, 19, 16, 14, 15, 15, 16, 16, 19, 16, 16, 15, 17, 15, 16, 17, 19, 18, 14, 16, 16, 15, 15, 16, 17, 16, 14, 15, 17, 16, 14, 16, 15, 15, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 665 240 [18, 17, 18, 15, 15, 15, 15, 15, 15, 16, 15, 17, 16, 15, 16, 14, 13, 16, 16, 14, 15, 18, 18, 18, 17, 15, 14, 17, 17, 15, 19, 17, 18, 16, 16, 16, 14, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 287
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 665 280 [16, 18, 15, 14, 13, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 287 * 287 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
