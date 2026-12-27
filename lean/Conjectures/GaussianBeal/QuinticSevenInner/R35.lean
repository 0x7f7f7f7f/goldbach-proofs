import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL35 : List Nat := [546, 547, 548, 549, 550, 551, 552, 553, 554]

set_option maxHeartbeats 0 in
theorem rowsOK35 : ∀ t ∈ rowsL35, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 546
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 546 0 [19, 15, 16, 17, 16, 16, 18, 15, 16, 15, 15, 16, 16, 15, 16, 16, 15, 15, 16, 17, 17, 15, 16, 15, 16, 17, 17, 16, 14, 17, 16, 18, 15, 15, 19, 17, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 546 40 [14, 17, 17, 14, 15, 17, 19, 15, 18, 16, 15, 15, 16, 16, 15, 14, 16, 17, 17, 15, 15, 20, 15, 16, 18, 19, 17, 14, 16, 15, 15, 15, 16, 15, 16, 16, 21, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 546 80 [16, 15, 14, 15, 14, 16, 15, 15, 16, 17, 15, 15, 16, 15, 14, 17, 15, 17, 20, 15, 14, 14, 17, 18, 15, 14, 15, 16, 16, 16, 15, 15, 16, 14, 16, 15, 15, 16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 546 120 [16, 16, 17, 15, 15, 17, 16, 16, 16, 15, 16, 15, 16, 19, 18, 15, 16, 17, 15, 14, 16, 17, 17, 17, 17, 15, 15, 16, 16, 14, 17, 15, 15, 17, 16, 15, 14, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 546 160 [14, 14, 19, 15, 18, 14, 14, 17, 15, 16, 15, 14, 16, 17, 14, 17, 18, 15, 16, 15, 16, 17, 16, 18, 17, 16, 19, 16, 16, 17, 16, 15, 15, 16, 15, 17, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 546 200 [15, 15, 15, 17, 17, 15, 17, 16, 16, 17, 15, 17, 15, 15, 17, 16, 15, 15, 15, 16, 14, 14, 15, 14, 16, 15, 16, 17, 14, 16, 15, 19, 16, 17, 16, 15, 17, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 546 240 [15, 18, 16, 15, 16, 17, 17, 17, 16, 18, 17, 14, 16, 15, 18, 16, 18, 16, 17, 15, 14, 14, 15, 15, 15, 16, 15, 15, 17, 15, 17, 16, 15, 14, 19, 14, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 546 280 [17, 15, 15, 15, 15, 14, 17, 16, 14, 15, 21, 16, 15, 19, 14, 15, 15, 16, 15, 17, 15, 16, 17, 16, 16, 19, 16, 15, 17, 15, 17, 15, 15, 17, 14, 15, 18, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 546 320 [20, 17, 14, 16, 17, 15, 16, 16, 14, 16, 16, 15, 17, 15, 15, 16, 16, 15, 15, 16, 18, 15, 16, 17, 14, 14, 17, 15, 18, 14, 14, 15, 15, 17, 17, 16, 19, 14, 20, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 546 360 [22, 18, 16, 15, 17, 17, 16, 16, 17, 17, 16, 16, 15, 14, 19, 15, 17, 15, 17, 15, 17, 17, 15, 13, 16, 16, 18, 16, 16, 16, 18, 15, 17, 15, 17, 14, 17, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 546 400 [17, 16, 16, 15, 17, 16, 16, 16, 16, 15, 16, 15, 17, 17, 15, 17, 14, 17, 14, 16, 15, 17, 17, 17, 17, 16, 16, 18, 16, 16, 17, 17, 16, 17, 17, 16, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 476
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 546 440 [15, 15, 17, 15, 14, 16, 16, 16, 16, 15, 16, 15, 15, 13, 14, 16, 14, 20, 16, 15, 16, 15, 14, 15, 15, 14, 17, 14, 15, 15, 17, 13, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 476 * 476 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 547
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 547 0 [17, 17, 14, 16, 16, 16, 14, 15, 15, 15, 15, 16, 16, 15, 14, 15, 17, 14, 17, 17, 18, 18, 17, 15, 22, 14, 18, 16, 14, 15, 15, 18, 14, 15, 15, 18, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 547 40 [15, 16, 15, 16, 16, 15, 14, 14, 16, 14, 16, 15, 16, 18, 16, 15, 14, 16, 16, 15, 18, 15, 15, 16, 18, 17, 15, 14, 16, 16, 16, 18, 16, 15, 17, 17, 13, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 547 80 [14, 16, 16, 17, 15, 17, 15, 17, 15, 15, 14, 15, 16, 15, 16, 16, 15, 16, 17, 15, 17, 15, 14, 15, 15, 14, 18, 16, 16, 16, 15, 20, 15, 16, 16, 16, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 547 120 [15, 17, 18, 20, 15, 15, 16, 14, 17, 16, 16, 18, 15, 15, 14, 16, 17, 16, 16, 17, 15, 17, 15, 16, 15, 14, 15, 15, 15, 14, 15, 14, 15, 22, 15, 13, 15, 18, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 547 160 [15, 14, 16, 15, 15, 16, 17, 16, 17, 16, 15, 19, 15, 15, 17, 16, 15, 16, 15, 15, 15, 18, 16, 15, 18, 15, 17, 15, 14, 16, 17, 17, 15, 17, 15, 17, 18, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 547 200 [16, 16, 16, 16, 16, 16, 16, 16, 15, 15, 16, 16, 15, 16, 15, 14, 15, 14, 15, 17, 16, 15, 14, 15, 17, 16, 15, 14, 16, 16, 15, 14, 15, 17, 16, 16, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 547 240 [19, 15, 15, 22, 17, 16, 18, 18, 16, 15, 16, 16, 16, 18, 15, 18, 18, 16, 15, 18, 15, 16, 14, 16, 16, 15, 17, 17, 16, 16, 17, 16, 16, 14, 16, 15, 14, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 547 280 [19, 14, 14, 15, 18, 16, 13, 15, 15, 16, 15, 15, 14, 15, 15, 16, 17, 16, 16, 15, 15, 18, 15, 15, 16, 15, 17, 15, 17, 15, 15, 16, 17, 16, 16, 16, 16, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 547 320 [16, 16, 17, 16, 15, 15, 16, 16, 19, 17, 17, 15, 16, 15, 15, 15, 17, 15, 18, 14, 16, 18, 20, 15, 15, 16, 16, 15, 15, 14, 16, 19, 19, 15, 16, 16, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 547 360 [20, 17, 15, 17, 15, 18, 14, 16, 17, 16, 15, 16, 15, 16, 17, 16, 15, 16, 15, 16, 17, 14, 15, 16, 16, 17, 16, 17, 16, 15, 17, 18, 17, 18, 17, 15, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 547 400 [17, 16, 17, 18, 14, 16, 15, 15, 15, 15, 16, 15, 14, 16, 16, 17, 16, 15, 17, 17, 16, 15, 17, 15, 15, 16, 17, 17, 16, 15, 16, 16, 16, 16, 17, 16, 19, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 475
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 547 440 [17, 15, 15, 16, 15, 17, 15, 18, 14, 15, 15, 16, 15, 16, 15, 14, 16, 16, 20, 14, 16, 14, 15, 17, 16, 14, 18, 16, 15, 15, 15, 17, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 475 * 475 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 548
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 548 0 [15, 15, 17, 16, 16, 16, 14, 16, 16, 16, 20, 16, 15, 16, 17, 15, 15, 15, 17, 15, 17, 17, 15, 16, 15, 15, 17, 15, 18, 18, 15, 16, 16, 15, 17, 19, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 548 40 [15, 16, 15, 17, 15, 14, 16, 16, 16, 15, 17, 16, 15, 16, 16, 15, 14, 16, 15, 15, 16, 15, 15, 18, 16, 17, 17, 14, 18, 15, 17, 17, 15, 16, 15, 17, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 548 80 [16, 17, 15, 20, 15, 15, 15, 16, 15, 15, 17, 14, 16, 18, 15, 14, 16, 17, 16, 18, 16, 15, 17, 15, 16, 15, 16, 15, 18, 21, 15, 15, 15, 17, 16, 17, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 548 120 [16, 17, 17, 15, 15, 16, 15, 14, 15, 18, 15, 15, 15, 18, 15, 15, 19, 14, 16, 16, 16, 15, 16, 15, 16, 17, 16, 15, 16, 13, 15, 17, 15, 15, 19, 15, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 548 160 [15, 17, 16, 16, 16, 15, 17, 15, 15, 17, 16, 17, 16, 15, 15, 14, 15, 14, 15, 16, 15, 16, 16, 15, 23, 20, 16, 16, 15, 15, 14, 16, 17, 17, 16, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 548 200 [15, 15, 16, 16, 17, 16, 14, 17, 15, 15, 14, 14, 16, 18, 15, 17, 15, 14, 18, 16, 18, 14, 18, 15, 16, 16, 18, 15, 16, 16, 15, 14, 17, 14, 15, 16, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 548 240 [15, 16, 15, 15, 17, 15, 17, 15, 16, 14, 14, 15, 15, 15, 15, 15, 17, 15, 16, 16, 15, 16, 15, 15, 15, 15, 14, 15, 15, 19, 14, 15, 15, 17, 15, 13, 19, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 548 280 [17, 18, 15, 16, 15, 16, 16, 15, 19, 16, 16, 16, 17, 15, 14, 17, 14, 15, 16, 17, 15, 15, 18, 15, 15, 14, 14, 16, 18, 15, 15, 16, 15, 15, 15, 17, 17, 18, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 548 320 [14, 16, 16, 16, 15, 16, 19, 16, 20, 16, 17, 16, 15, 16, 16, 16, 16, 17, 16, 16, 16, 17, 16, 18, 17, 15, 16, 16, 14, 18, 15, 15, 17, 15, 17, 15, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 548 360 [14, 15, 18, 16, 17, 15, 15, 17, 17, 15, 16, 14, 16, 15, 16, 15, 16, 15, 15, 15, 17, 15, 15, 15, 15, 15, 17, 16, 15, 20, 15, 16, 16, 15, 17, 16, 17, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 548 400 [14, 15, 19, 16, 14, 17, 15, 17, 17, 14, 15, 16, 16, 16, 15, 14, 16, 15, 16, 16, 18, 16, 14, 16, 16, 16, 16, 15, 14, 16, 16, 16, 15, 14, 16, 14, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 474
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 548 440 [15, 15, 15, 15, 17, 14, 17, 17, 17, 16, 14, 16, 16, 17, 15, 15, 16, 15, 18, 16, 15, 15, 18, 15, 15, 16, 17, 15, 17, 16, 17, 16, 13, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 474 * 474 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 549
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 549 0 [16, 15, 18, 16, 15, 15, 15, 14, 15, 16, 17, 15, 15, 17, 15, 17, 15, 15, 19, 17, 16, 18, 15, 18, 14, 16, 14, 14, 17, 19, 16, 16, 18, 15, 16, 14, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 549 40 [16, 17, 16, 16, 17, 15, 16, 16, 18, 15, 17, 15, 16, 15, 14, 15, 15, 15, 16, 14, 15, 15, 16, 16, 16, 15, 15, 17, 15, 16, 17, 17, 15, 15, 16, 15, 17, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 549 80 [15, 16, 17, 15, 17, 16, 17, 20, 16, 18, 16, 17, 15, 15, 16, 15, 16, 17, 15, 17, 19, 18, 16, 16, 17, 16, 15, 15, 17, 16, 14, 15, 16, 18, 15, 14, 17, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 549 120 [15, 15, 17, 16, 16, 17, 16, 16, 15, 13, 16, 17, 16, 14, 15, 16, 15, 19, 13, 14, 15, 17, 15, 15, 16, 16, 16, 17, 15, 16, 16, 17, 16, 17, 16, 16, 13, 18, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 549 160 [16, 18, 17, 17, 15, 16, 14, 13, 17, 17, 16, 15, 14, 17, 17, 15, 13, 14, 14, 16, 16, 16, 15, 18, 17, 15, 17, 16, 16, 14, 14, 17, 15, 15, 15, 15, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 549 200 [17, 18, 14, 15, 16, 20, 15, 15, 17, 16, 17, 16, 15, 16, 17, 17, 16, 15, 15, 18, 18, 17, 16, 15, 17, 15, 16, 14, 14, 17, 15, 19, 17, 15, 16, 16, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 549 240 [15, 16, 15, 14, 19, 16, 15, 17, 13, 17, 15, 16, 15, 18, 16, 14, 14, 16, 18, 17, 17, 15, 17, 16, 15, 18, 15, 18, 16, 17, 16, 15, 15, 15, 16, 18, 16, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 296
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 549 280 [16, 15, 16, 15, 16, 15, 15, 17, 13, 15, 17, 17, 17, 14, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h296 : y < 297
    · obtain rfl : y = 296 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h297 : y < 337
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 549 297 [14, 14, 15, 17, 14, 17, 16, 16, 18, 15, 17, 16, 19, 15, 16, 16, 14, 17, 14, 15, 14, 16, 17, 16, 16, 14, 16, 15, 14, 17, 15, 19, 16, 17, 14, 16, 16, 18, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h337 : y < 377
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 549 337 [15, 16, 15, 14, 18, 15, 15, 16, 15, 17, 15, 18, 15, 14, 15, 16, 18, 15, 14, 14, 15, 15, 18, 14, 14, 15, 15, 20, 15, 16, 15, 16, 15, 17, 17, 15, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h377 : y < 417
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 549 377 [15, 15, 16, 16, 16, 17, 15, 16, 14, 14, 15, 17, 16, 15, 17, 14, 16, 16, 15, 18, 16, 15, 14, 14, 17, 16, 15, 17, 15, 17, 15, 15, 20, 15, 13, 16, 17, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h417 : y < 457
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 549 417 [14, 18, 15, 16, 16, 14, 15, 17, 19, 16, 16, 14, 17, 15, 15, 15, 16, 14, 16, 19, 17, 15, 15, 16, 17, 16, 14, 15, 16, 17, 15, 16, 17, 16, 15, 16, 17, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h457 : y < 473
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 549 457 [17, 17, 15, 16, 17, 18, 16, 14, 16, 15, 15, 18, 14, 16, 14, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 473 * 473 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 550
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 550 0 [16, 14, 16, 17, 16, 13, 16, 15, 16, 15, 16, 16, 16, 17, 16, 15, 15, 16, 15, 16, 16, 14, 16, 16, 14, 17, 15, 16, 15, 16, 16, 16, 15, 16, 17, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 550 40 [18, 17, 17, 15, 15, 15, 15, 16, 14, 17, 16, 17, 17, 15, 15, 15, 13, 16, 16, 17, 15, 15, 15, 16, 17, 15, 15, 15, 15, 16, 16, 16, 14, 16, 15, 16, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 550 80 [14, 17, 14, 14, 14, 16, 16, 15, 15, 14, 17, 17, 15, 16, 18, 17, 15, 15, 15, 15, 15, 14, 15, 17, 15, 16, 16, 15, 16, 17, 14, 15, 15, 18, 16, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 550 120 [20, 15, 17, 14, 16, 15, 16, 16, 14, 19, 17, 16, 18, 16, 18, 16, 17, 17, 15, 15, 18, 16, 18, 15, 15, 15, 14, 17, 17, 16, 18, 16, 16, 14, 15, 14, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 550 160 [14, 14, 17, 17, 16, 17, 17, 14, 15, 16, 15, 18, 16, 17, 17, 16, 16, 16, 16, 16, 15, 16, 15, 15, 15, 16, 15, 14, 14, 13, 15, 16, 17, 16, 18, 16, 15, 20, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 550 200 [15, 16, 16, 17, 17, 16, 15, 15, 16, 18, 14, 14, 15, 14, 15, 15, 16, 14, 17, 18, 16, 15, 15, 15, 16, 21, 16, 16, 14, 15, 17, 17, 16, 19, 15, 14, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 550 240 [15, 16, 17, 17, 18, 15, 17, 14, 15, 14, 16, 15, 15, 20, 16, 19, 15, 15, 16, 16, 16, 16, 16, 15, 17, 16, 16, 15, 15, 16, 15, 15, 15, 16, 15, 16, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 550 280 [15, 18, 15, 16, 16, 16, 16, 15, 15, 14, 14, 17, 15, 15, 17, 16, 16, 15, 19, 14, 14, 16, 19, 15, 15, 17, 18, 16, 16, 14, 17, 15, 16, 15, 15, 17, 15, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 550 320 [16, 14, 18, 13, 16, 17, 17, 14, 15, 16, 17, 15, 16, 14, 16, 16, 15, 17, 15, 18, 16, 17, 16, 14, 15, 17, 18, 16, 14, 16, 15, 15, 16, 15, 18, 15, 15, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 550 360 [15, 17, 14, 16, 20, 14, 16, 14, 16, 16, 18, 14, 15, 16, 17, 14, 16, 17, 16, 16, 15, 15, 14, 14, 16, 16, 16, 16, 16, 16, 18, 17, 15, 15, 17, 22, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 550 400 [16, 16, 16, 16, 15, 18, 16, 16, 15, 14, 19, 15, 16, 16, 15, 16, 16, 15, 15, 16, 16, 18, 14, 15, 15, 16, 15, 15, 18, 17, 17, 14, 15, 15, 18, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 471
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 550 440 [16, 18, 16, 17, 17, 18, 17, 17, 15, 15, 17, 16, 16, 16, 15, 15, 15, 15, 15, 16, 15, 14, 17, 17, 17, 15, 16, 16, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 471 * 471 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 551
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 551 0 [17, 17, 17, 16, 15, 15, 17, 17, 16, 18, 15, 17, 17, 17, 17, 15, 15, 16, 17, 16, 15, 15, 16, 16, 16, 15, 17, 18, 17, 15, 16, 16, 15, 16, 16, 15, 14, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 551 40 [17, 16, 16, 16, 16, 15, 15, 16, 16, 15, 16, 15, 18, 16, 17, 14, 15, 15, 15, 15, 16, 15, 16, 14, 15, 18, 14, 15, 16, 17, 16, 17, 14, 15, 16, 16, 15, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 551 80 [15, 16, 16, 15, 15, 15, 16, 16, 16, 15, 15, 17, 16, 14, 15, 15, 14, 16, 15, 16, 14, 16, 15, 15, 16, 18, 16, 15, 16, 16, 14, 16, 18, 19, 15, 15, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 551 120 [14, 16, 15, 19, 17, 15, 15, 14, 16, 17, 16, 16, 16, 15, 17, 16, 17, 15, 17, 14, 16, 15, 15, 16, 15, 14, 15, 16, 19, 15, 15, 13, 15, 15, 15, 16, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 551 160 [14, 15, 15, 15, 15, 16, 16, 15, 16, 14, 15, 16, 15, 15, 18, 19, 18, 16, 15, 14, 16, 15, 16, 16, 16, 14, 16, 16, 17, 16, 18, 17, 17, 16, 15, 14, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 551 200 [15, 15, 15, 16, 16, 16, 14, 16, 16, 15, 16, 16, 14, 16, 16, 15, 15, 15, 14, 17, 14, 13, 16, 15, 16, 20, 16, 18, 15, 16, 16, 16, 14, 20, 17, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 551 240 [17, 15, 16, 17, 16, 17, 15, 17, 16, 14, 15, 15, 16, 19, 16, 16, 14, 15, 15, 13, 19, 15, 17, 16, 15, 18, 17, 14, 17, 17, 15, 16, 14, 15, 17, 16, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 551 280 [17, 15, 18, 15, 16, 17, 19, 16, 14, 15, 14, 17, 16, 14, 15, 15, 16, 17, 15, 15, 14, 14, 15, 15, 16, 15, 18, 14, 15, 16, 14, 16, 16, 17, 16, 17, 16, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 551 320 [14, 18, 15, 18, 19, 14, 16, 16, 14, 15, 16, 16, 15, 15, 15, 17, 15, 15, 15, 16, 15, 16, 16, 13, 15, 16, 16, 15, 19, 16, 17, 18, 16, 16, 15, 17, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 551 360 [14, 18, 16, 15, 16, 18, 15, 17, 14, 20, 16, 14, 18, 15, 18, 17, 17, 14, 13, 17, 17, 19, 15, 16, 16, 14, 15, 15, 17, 14, 16, 16, 15, 15, 15, 13, 17, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 551 400 [17, 16, 15, 18, 13, 15, 16, 15, 14, 15, 16, 15, 15, 16, 15, 14, 16, 15, 16, 16, 17, 14, 17, 16, 17, 15, 16, 21, 17, 15, 17, 16, 16, 15, 16, 16, 18, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 470
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 551 440 [17, 16, 14, 15, 15, 16, 16, 17, 16, 17, 18, 16, 19, 16, 17, 17, 16, 15, 17, 14, 14, 15, 16, 17, 20, 14, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 470 * 470 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 552
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 552 0 [17, 16, 17, 17, 17, 16, 18, 16, 19, 15, 17, 16, 14, 16, 15, 15, 16, 18, 18, 16, 17, 14, 16, 15, 15, 16, 14, 14, 14, 16, 17, 16, 15, 14, 14, 14, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 552 40 [14, 17, 16, 15, 14, 17, 18, 15, 18, 16, 17, 16, 15, 16, 15, 16, 17, 16, 18, 16, 19, 16, 17, 15, 16, 15, 16, 16, 15, 17, 15, 15, 16, 16, 16, 18, 17, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 552 80 [16, 14, 15, 15, 15, 15, 15, 15, 15, 14, 15, 16, 16, 15, 19, 16, 16, 15, 15, 14, 15, 15, 16, 17, 18, 15, 16, 16, 16, 14, 15, 15, 17, 15, 19, 15, 15, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 552 120 [16, 17, 17, 17, 16, 15, 15, 17, 16, 15, 17, 15, 16, 16, 16, 16, 18, 19, 16, 14, 15, 17, 16, 15, 15, 15, 16, 17, 15, 14, 15, 15, 18, 16, 17, 15, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 552 160 [16, 14, 18, 16, 16, 15, 14, 16, 16, 18, 16, 17, 16, 16, 15, 16, 15, 15, 15, 15, 17, 16, 16, 16, 16, 17, 20, 15, 17, 18, 17, 16, 14, 16, 15, 15, 16, 17, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 552 200 [15, 15, 15, 17, 14, 17, 14, 16, 15, 16, 15, 17, 15, 16, 18, 15, 15, 16, 14, 15, 16, 14, 16, 16, 15, 18, 15, 13, 15, 17, 14, 18, 16, 16, 17, 17, 18, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 552 240 [15, 15, 16, 17, 15, 16, 17, 16, 16, 17, 15, 15, 16, 14, 21, 17, 15, 16, 17, 19, 16, 14, 15, 16, 16, 15, 17, 17, 18, 14, 14, 17, 15, 16, 15, 17, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 552 280 [15, 16, 15, 15, 15, 16, 19, 15, 15, 15, 18, 18, 17, 16, 15, 16, 15, 16, 15, 14, 18, 16, 16, 16, 16, 16, 16, 18, 18, 18, 18, 14, 15, 16, 14, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 552 320 [17, 17, 15, 16, 18, 16, 16, 16, 16, 15, 16, 15, 15, 16, 14, 17, 19, 15, 15, 15, 14, 18, 18, 14, 14, 14, 15, 15, 16, 15, 16, 17, 14, 15, 16, 15, 15, 18, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 552 360 [15, 17, 15, 17, 16, 18, 15, 18, 17, 18, 16, 17, 17, 17, 15, 16, 16, 15, 14, 15, 16, 17, 15, 15, 15, 19, 21, 14, 15, 15, 18, 15, 18, 15, 15, 15, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 552 400 [17, 14, 15, 16, 17, 15, 15, 18, 16, 16, 14, 18, 15, 15, 16, 17, 14, 16, 15, 16, 16, 17, 17, 17, 17, 15, 18, 17, 15, 15, 17, 16, 15, 18, 15, 15, 14, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 469
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 552 440 [16, 15, 16, 17, 16, 14, 16, 16, 15, 16, 16, 16, 15, 16, 17, 15, 15, 17, 15, 15, 15, 14, 17, 15, 17, 14, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 469 * 469 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 553
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 553 0 [17, 15, 18, 18, 16, 14, 17, 16, 16, 14, 14, 16, 16, 15, 16, 15, 16, 16, 15, 15, 16, 16, 15, 21, 16, 16, 19, 16, 15, 16, 17, 16, 15, 14, 15, 16, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 553 40 [14, 16, 15, 15, 19, 16, 15, 17, 16, 15, 16, 19, 18, 15, 14, 16, 14, 17, 15, 14, 14, 18, 14, 15, 16, 15, 17, 16, 14, 16, 15, 15, 16, 17, 16, 18, 18, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 553 80 [16, 15, 16, 15, 15, 19, 14, 17, 17, 14, 16, 16, 16, 14, 16, 15, 17, 14, 17, 15, 14, 15, 16, 16, 15, 16, 15, 18, 16, 15, 17, 16, 14, 16, 18, 14, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 553 120 [15, 16, 18, 14, 17, 15, 16, 16, 15, 16, 17, 15, 16, 15, 15, 16, 18, 16, 16, 15, 15, 18, 15, 15, 14, 17, 17, 14, 18, 16, 14, 15, 15, 15, 17, 14, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 553 160 [16, 15, 15, 17, 16, 17, 16, 16, 16, 16, 14, 16, 17, 15, 15, 18, 15, 15, 16, 18, 16, 15, 14, 13, 14, 15, 16, 18, 14, 18, 15, 15, 17, 14, 16, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 553 200 [15, 16, 16, 18, 16, 16, 20, 18, 15, 17, 15, 15, 15, 16, 15, 15, 15, 14, 17, 15, 15, 16, 15, 19, 14, 16, 14, 15, 16, 14, 16, 17, 15, 16, 15, 14, 17, 16, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 553 240 [16, 16, 16, 15, 17, 15, 16, 15, 18, 16, 17, 17, 16, 18, 15, 16, 14, 15, 17, 18, 16, 16, 15, 15, 16, 17, 15, 16, 15, 15, 15, 15, 15, 16, 17, 16, 18, 13, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 553 280 [14, 16, 16, 16, 17, 16, 14, 15, 17, 16, 17, 16, 17, 15, 15, 18, 16, 17, 16, 16, 15, 16, 19, 17, 15, 15, 15, 16, 15, 16, 16, 16, 15, 16, 15, 17, 16, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 553 320 [15, 16, 18, 14, 16, 19, 15, 17, 16, 15, 15, 15, 14, 14, 14, 15, 16, 16, 15, 16, 16, 14, 16, 18, 15, 14, 16, 15, 14, 14, 15, 17, 18, 17, 16, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 553 360 [16, 15, 16, 16, 15, 16, 17, 15, 15, 15, 16, 16, 16, 15, 15, 14, 14, 15, 17, 16, 16, 15, 15, 14, 18, 16, 17, 16, 18, 16, 16, 17, 16, 17, 13, 16, 15, 18, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 553 400 [15, 16, 15, 16, 17, 17, 16, 15, 17, 14, 17, 14, 15, 16, 15, 17, 14, 14, 16, 16, 17, 15, 16, 17, 17, 15, 15, 15, 14, 15, 18, 19, 17, 15, 17, 18, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 468
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 553 440 [18, 16, 15, 17, 16, 14, 16, 16, 17, 15, 15, 13, 16, 17, 14, 17, 14, 16, 17, 16, 16, 17, 15, 17, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 468 * 468 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 554
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 554 0 [17, 14, 15, 15, 19, 18, 15, 15, 17, 19, 16, 20, 16, 15, 16, 19, 16, 18, 15, 15, 20, 14, 19, 17, 16, 16, 15, 18, 15, 16, 17, 15, 15, 17, 17, 16, 16, 16, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 554 40 [16, 16, 17, 16, 16, 15, 16, 19, 17, 15, 16, 16, 16, 16, 16, 15, 15, 17, 16, 15, 14, 17, 15, 18, 17, 14, 15, 15, 17, 25, 16, 16, 14, 15, 15, 14, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 554 80 [18, 16, 16, 16, 15, 17, 15, 16, 17, 14, 15, 16, 16, 18, 18, 17, 15, 14, 17, 17, 16, 16, 16, 16, 15, 15, 14, 16, 15, 14, 15, 16, 13, 16, 15, 17, 16, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 554 120 [16, 16, 16, 15, 14, 16, 16, 15, 19, 15, 18, 19, 16, 17, 16, 15, 14, 16, 15, 17, 16, 17, 15, 16, 16, 16, 20, 15, 15, 16, 18, 16, 15, 15, 16, 16, 18, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 554 160 [16, 14, 16, 17, 17, 14, 15, 15, 17, 16, 13, 15, 18, 15, 16, 14, 15, 15, 17, 14, 16, 16, 16, 14, 15, 16, 17, 15, 15, 14, 16, 14, 17, 14, 13, 16, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 554 200 [17, 15, 16, 15, 17, 15, 17, 17, 16, 16, 19, 17, 14, 17, 15, 15, 15, 18, 15, 17, 16, 16, 15, 17, 18, 17, 14, 16, 17, 15, 15, 15, 15, 15, 15, 16, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 554 240 [17, 15, 15, 14, 14, 17, 16, 15, 16, 19, 15, 15, 15, 17, 14, 17, 16, 15, 15, 17, 14, 17, 18, 17, 15, 18, 15, 15, 17, 15, 16, 18, 16, 17, 17, 17, 16, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 554 280 [16, 15, 16, 17, 17, 15, 18, 16, 15, 14, 17, 14, 19, 17, 15, 17, 17, 14, 17, 15, 16, 14, 16, 14, 16, 14, 15, 14, 16, 15, 15, 15, 15, 16, 17, 14, 16, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 554 320 [16, 14, 14, 18, 16, 15, 16, 15, 16, 16, 15, 16, 16, 15, 15, 18, 15, 15, 16, 17, 16, 17, 16, 16, 15, 17, 15, 16, 15, 16, 17, 17, 17, 15, 15, 15, 13, 19, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 554 360 [15, 15, 16, 16, 13, 15, 15, 16, 14, 17, 14, 15, 18, 16, 18, 17, 16, 14, 15, 16, 15, 16, 17, 15, 14, 15, 18, 15, 18, 19, 15, 15, 15, 16, 16, 16, 14, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 554 400 [15, 15, 22, 16, 15, 16, 18, 16, 19, 17, 17, 15, 16, 15, 15, 14, 14, 14, 21, 15, 16, 15, 16, 16, 15, 15, 15, 17, 15, 16, 17, 15, 15, 16, 17, 16, 18, 13, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 467
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 554 440 [18, 14, 17, 15, 17, 14, 18, 15, 16, 17, 15, 17, 15, 16, 16, 15, 14, 16, 15, 16, 15, 15, 15, 16, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 467 * 467 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
