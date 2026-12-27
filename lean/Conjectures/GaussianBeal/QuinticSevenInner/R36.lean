import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL36 : List Nat := [555, 556, 557, 558, 559, 560, 561, 562, 563]

set_option maxHeartbeats 0 in
theorem rowsOK36 : ∀ t ∈ rowsL36, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 555
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 555 0 [15, 16, 15, 16, 18, 14, 16, 15, 15, 17, 15, 14, 18, 16, 16, 15, 14, 16, 18, 17, 16, 16, 15, 17, 16, 15, 16, 16, 17, 16, 16, 16, 15, 19, 16, 16, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 555 40 [16, 16, 17, 18, 14, 17, 15, 15, 16, 16, 15, 14, 18, 17, 16, 15, 16, 16, 16, 17, 14, 15, 17, 17, 16, 17, 14, 15, 15, 16, 15, 15, 17, 17, 15, 16, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 555 80 [15, 17, 14, 16, 16, 15, 18, 17, 17, 17, 15, 15, 17, 14, 17, 15, 18, 16, 17, 17, 14, 16, 17, 15, 17, 14, 15, 18, 15, 16, 14, 15, 16, 16, 15, 15, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 555 120 [14, 15, 14, 15, 16, 15, 15, 16, 16, 15, 15, 16, 15, 17, 13, 14, 20, 15, 16, 15, 17, 17, 16, 18, 15, 18, 15, 15, 17, 15, 16, 17, 16, 18, 14, 16, 17, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 555 160 [17, 15, 15, 18, 15, 16, 15, 15, 15, 14, 16, 15, 17, 16, 20, 16, 15, 15, 17, 16, 16, 16, 15, 15, 15, 15, 15, 15, 15, 17, 16, 17, 16, 15, 16, 16, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 555 200 [15, 16, 16, 17, 16, 15, 16, 17, 17, 16, 16, 18, 16, 16, 16, 15, 18, 17, 18, 16, 17, 16, 15, 15, 16, 17, 15, 15, 17, 15, 17, 15, 14, 17, 17, 17, 16, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 555 240 [16, 15, 15, 14, 14, 15, 17, 16, 15, 15, 15, 19, 17, 17, 15, 14, 14, 15, 15, 15, 17, 16, 15, 17, 16, 15, 16, 16, 17, 15, 18, 18, 18, 14, 15, 16, 14, 20, 19, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 555 280 [17, 15, 15, 15, 15, 16, 16, 18, 15, 16, 14, 16, 16, 15, 15, 15, 17, 17, 16, 15, 15, 15, 15, 15, 21, 15, 16, 14, 15, 16, 17, 15, 16, 17, 16, 16, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 555 320 [16, 15, 15, 16, 15, 16, 15, 14, 16, 16, 16, 15, 17, 17, 15, 15, 17, 15, 18, 17, 16, 16, 15, 18, 15, 14, 16, 14, 16, 16, 19, 18, 18, 15, 15, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 555 360 [14, 15, 18, 17, 17, 14, 16, 16, 14, 15, 14, 15, 14, 16, 16, 16, 18, 15, 15, 18, 15, 15, 16, 15, 16, 19, 19, 15, 15, 18, 15, 16, 17, 15, 20, 15, 18, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 555 400 [17, 19, 16, 15, 19, 16, 15, 15, 17, 16, 15, 17, 15, 16, 16, 15, 17, 15, 15, 17, 17, 17, 16, 17, 18, 14, 17, 17, 16, 14, 15, 15, 17, 15, 15, 18, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 466
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 555 440 [16, 19, 16, 15, 15, 19, 15, 15, 15, 14, 16, 16, 17, 16, 17, 17, 15, 17, 17, 16, 16, 15, 17, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 466 * 466 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 556
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 556 0 [14, 15, 17, 17, 17, 18, 15, 18, 15, 15, 14, 16, 14, 18, 16, 16, 15, 15, 19, 15, 18, 15, 17, 15, 15, 16, 16, 15, 14, 15, 16, 16, 15, 16, 16, 16, 15, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 556 40 [19, 16, 16, 14, 17, 19, 18, 19, 16, 19, 18, 15, 16, 14, 17, 14, 15, 17, 15, 16, 17, 16, 18, 16, 16, 16, 15, 16, 16, 15, 17, 21, 15, 16, 16, 17, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 556 80 [16, 16, 16, 15, 17, 15, 17, 14, 15, 16, 16, 17, 15, 16, 15, 15, 15, 16, 17, 16, 15, 16, 16, 16, 16, 17, 16, 15, 19, 18, 15, 15, 16, 14, 14, 16, 16, 18, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 556 120 [17, 16, 14, 16, 20, 15, 15, 17, 14, 18, 16, 15, 16, 15, 17, 16, 15, 16, 15, 17, 16, 16, 15, 14, 16, 14, 16, 15, 16, 22, 17, 16, 16, 18, 15, 15, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 556 160 [15, 17, 15, 15, 16, 16, 15, 16, 15, 16, 14, 16, 15, 15, 16, 15, 15, 17, 17, 14, 18, 16, 17, 14, 16, 15, 15, 16, 16, 16, 16, 14, 15, 17, 14, 16, 18, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 556 200 [18, 17, 16, 16, 20, 15, 15, 16, 15, 16, 15, 16, 15, 17, 16, 15, 15, 15, 15, 15, 16, 16, 18, 18, 16, 15, 16, 15, 17, 16, 16, 15, 17, 15, 16, 16, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 556 240 [15, 16, 16, 16, 15, 15, 16, 15, 17, 15, 15, 16, 14, 15, 14, 15, 17, 17, 16, 15, 17, 16, 17, 17, 16, 16, 18, 15, 15, 15, 14, 15, 14, 16, 19, 15, 19, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 556 280 [16, 16, 15, 15, 15, 15, 16, 15, 19, 16, 15, 17, 16, 16, 16, 16, 16, 16, 17, 15, 15, 15, 16, 15, 15, 13, 15, 17, 15, 16, 18, 17, 17, 15, 15, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 556 320 [14, 15, 15, 15, 19, 16, 14, 17, 14, 17, 15, 14, 15, 17, 15, 17, 17, 15, 16, 16, 17, 17, 16, 17, 15, 15, 15, 17, 16, 16, 16, 19, 16, 16, 15, 15, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 556 360 [15, 16, 16, 16, 17, 16, 15, 16, 17, 16, 16, 16, 15, 16, 17, 15, 14, 14, 16, 16, 17, 18, 15, 15, 15, 17, 15, 15, 16, 14, 16, 15, 16, 16, 15, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 556 400 [15, 16, 16, 16, 15, 20, 16, 17, 16, 14, 20, 16, 17, 16, 15, 15, 15, 16, 18, 14, 16, 15, 15, 14, 16, 15, 15, 14, 16, 16, 16, 15, 16, 15, 17, 16, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 464
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 556 440 [16, 16, 18, 16, 15, 15, 15, 15, 15, 18, 16, 16, 15, 16, 17, 16, 16, 16, 17, 16, 17, 18, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 464 * 464 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 557
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 557 0 [17, 17, 17, 17, 15, 15, 20, 15, 17, 24, 15, 14, 15, 16, 15, 15, 15, 15, 17, 14, 15, 17, 16, 15, 15, 16, 15, 15, 15, 15, 17, 15, 16, 15, 15, 15, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 557 40 [15, 16, 15, 15, 16, 15, 17, 16, 15, 15, 16, 14, 15, 14, 16, 16, 15, 19, 15, 16, 17, 15, 16, 15, 15, 17, 15, 14, 17, 14, 18, 13, 15, 16, 16, 15, 15, 15, 15, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 557 80 [17, 16, 14, 14, 15, 15, 16, 14, 18, 16, 20, 16, 16, 16, 15, 15, 16, 16, 18, 13, 16, 14, 15, 16, 14, 15, 15, 15, 18, 16, 15, 14, 16, 17, 16, 15, 23, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 557 120 [16, 16, 15, 19, 17, 15, 18, 17, 16, 17, 16, 18, 15, 16, 15, 16, 15, 14, 15, 14, 15, 16, 15, 16, 15, 15, 16, 15, 15, 17, 15, 14, 15, 15, 16, 14, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 557 160 [16, 21, 15, 15, 17, 15, 14, 15, 15, 17, 16, 16, 15, 15, 16, 15, 14, 19, 19, 16, 22, 18, 15, 15, 17, 17, 15, 17, 15, 16, 14, 15, 17, 17, 13, 17, 19, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 557 200 [19, 15, 16, 20, 16, 16, 16, 18, 17, 21, 15, 18, 16, 17, 15, 14, 15, 14, 17, 15, 16, 15, 15, 21, 15, 15, 15, 16, 17, 14, 17, 16, 18, 14, 13, 16, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 557 240 [17, 16, 17, 15, 16, 16, 15, 18, 18, 15, 17, 16, 15, 16, 15, 16, 16, 20, 17, 17, 16, 16, 16, 16, 15, 16, 14, 15, 15, 16, 15, 19, 14, 18, 16, 15, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 557 280 [16, 18, 19, 18, 16, 16, 17, 15, 15, 16, 15, 15, 17, 16, 15, 16, 17, 14, 16, 17, 18, 17, 16, 17, 16, 16, 15, 16, 15, 17, 16, 16, 15, 15, 16, 15, 16, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 557 320 [15, 16, 16, 16, 15, 15, 17, 16, 18, 16, 17, 16, 14, 14, 15, 15, 15, 18, 15, 17, 14, 16, 14, 16, 14, 17, 15, 15, 15, 15, 14, 17, 15, 18, 16, 15, 14, 18, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 557 360 [16, 16, 16, 16, 15, 15, 16, 14, 18, 15, 19, 16, 17, 14, 14, 16, 15, 16, 16, 15, 15, 15, 15, 17, 16, 16, 17, 16, 16, 15, 15, 18, 14, 13, 17, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 557 400 [17, 16, 22, 17, 16, 14, 16, 16, 16, 17, 15, 15, 15, 15, 22, 15, 15, 16, 17, 14, 15, 16, 14, 17, 16, 19, 15, 16, 16, 18, 17, 16, 19, 15, 19, 15, 18, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 463
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 557 440 [16, 14, 15, 16, 16, 15, 15, 14, 17, 15, 15, 16, 17, 17, 17, 15, 17, 15, 16, 16, 13, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 463 * 463 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 558
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 558 0 [17, 16, 18, 14, 19, 17, 16, 17, 17, 16, 16, 14, 15, 16, 16, 16, 14, 16, 16, 16, 16, 17, 15, 17, 15, 19, 15, 16, 15, 18, 19, 14, 16, 15, 15, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 558 40 [15, 19, 14, 15, 15, 16, 19, 16, 20, 16, 18, 17, 16, 19, 15, 17, 17, 15, 15, 16, 16, 16, 15, 18, 14, 14, 15, 15, 15, 17, 16, 15, 15, 16, 15, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 558 80 [15, 16, 14, 15, 16, 16, 15, 15, 16, 15, 15, 14, 13, 15, 16, 19, 16, 15, 15, 15, 15, 15, 17, 15, 18, 16, 18, 16, 16, 16, 14, 14, 16, 17, 16, 18, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 558 120 [15, 16, 18, 15, 17, 15, 16, 18, 14, 17, 16, 16, 18, 17, 16, 15, 15, 17, 16, 18, 16, 14, 15, 16, 15, 20, 15, 15, 18, 14, 14, 15, 16, 15, 17, 15, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 558 160 [16, 18, 18, 17, 14, 15, 16, 15, 15, 16, 14, 14, 17, 16, 15, 18, 16, 15, 16, 16, 16, 17, 15, 17, 16, 15, 15, 15, 15, 15, 16, 16, 17, 15, 15, 16, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 558 200 [17, 15, 17, 17, 15, 14, 15, 15, 17, 16, 14, 16, 16, 14, 14, 14, 17, 17, 15, 16, 15, 16, 16, 17, 16, 16, 17, 17, 17, 18, 15, 16, 14, 15, 17, 16, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 558 240 [15, 16, 17, 15, 16, 16, 16, 14, 15, 17, 15, 17, 15, 19, 18, 15, 15, 17, 16, 15, 14, 14, 16, 15, 16, 15, 15, 16, 16, 15, 15, 14, 14, 16, 16, 15, 19, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 558 280 [16, 16, 15, 14, 14, 17, 16, 15, 16, 16, 15, 16, 16, 14, 16, 16, 16, 16, 19, 14, 18, 17, 15, 15, 15, 16, 15, 17, 14, 15, 15, 17, 14, 17, 15, 16, 15, 18, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 558 320 [15, 14, 15, 14, 19, 23, 16, 13, 15, 16, 18, 19, 16, 16, 15, 16, 16, 15, 15, 14, 15, 17, 17, 16, 16, 15, 16, 15, 15, 16, 16, 15, 15, 17, 16, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 558 360 [15, 18, 14, 15, 17, 15, 15, 15, 18, 15, 17, 18, 15, 19, 15, 17, 15, 17, 17, 17, 15, 16, 15, 18, 15, 16, 16, 14, 14, 15, 15, 17, 16, 15, 17, 15, 15, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 558 400 [17, 16, 18, 16, 15, 16, 15, 17, 15, 15, 15, 15, 16, 17, 15, 17, 16, 17, 18, 18, 16, 16, 16, 15, 15, 20, 18, 15, 16, 15, 17, 19, 15, 18, 16, 16, 16, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 462
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 558 440 [15, 16, 16, 14, 15, 16, 16, 16, 16, 15, 16, 17, 17, 15, 14, 16, 19, 14, 15, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 462 * 462 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 559
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 559 0 [17, 15, 22, 19, 20, 17, 18, 17, 16, 17, 20, 17, 17, 16, 15, 17, 14, 15, 16, 19, 15, 16, 17, 15, 17, 15, 17, 16, 16, 14, 14, 17, 15, 15, 16, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 559 40 [15, 16, 17, 16, 16, 16, 17, 15, 15, 15, 15, 17, 16, 14, 16, 15, 15, 17, 18, 18, 15, 15, 20, 19, 16, 14, 14, 15, 15, 15, 15, 16, 19, 16, 15, 16, 17, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 559 80 [16, 15, 18, 15, 15, 16, 17, 16, 17, 16, 16, 16, 16, 17, 17, 17, 15, 15, 16, 14, 13, 16, 15, 19, 19, 17, 16, 15, 16, 16, 16, 17, 16, 17, 16, 15, 14, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 559 120 [15, 17, 15, 15, 15, 17, 15, 14, 19, 14, 16, 15, 15, 20, 16, 17, 15, 18, 15, 15, 16, 17, 15, 18, 14, 15, 15, 17, 16, 15, 15, 16, 16, 15, 16, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 559 160 [15, 15, 17, 15, 17, 19, 18, 17, 15, 14, 17, 18, 14, 15, 18, 18, 16, 16, 15, 15, 15, 19, 16, 16, 16, 15, 16, 14, 15, 16, 13, 16, 16, 18, 14, 16, 17, 18, 19, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 559 200 [18, 15, 15, 15, 20, 14, 15, 18, 16, 16, 16, 15, 15, 15, 18, 16, 16, 17, 17, 16, 15, 16, 15, 15, 15, 16, 16, 14, 15, 14, 15, 16, 15, 17, 16, 17, 14, 14, 17, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 559 240 [14, 16, 15, 17, 15, 17, 15, 17, 16, 16, 16, 17, 16, 16, 17, 16, 15, 15, 15, 16, 15, 15, 14, 16, 17, 16, 17, 16, 15, 16, 15, 18, 16, 15, 19, 16, 19, 15, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 559 280 [17, 17, 15, 15, 16, 16, 17, 17, 16, 17, 14, 17, 17, 15, 17, 15, 16, 15, 16, 18, 15, 15, 18, 20, 16, 15, 14, 16, 15, 15, 15, 16, 15, 18, 18, 16, 16, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 559 320 [14, 14, 14, 15, 17, 15, 15, 16, 16, 14, 15, 16, 16, 18, 16, 17, 15, 16, 17, 16, 15, 15, 15, 16, 16, 16, 18, 17, 15, 15, 15, 16, 14, 15, 17, 18, 17, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 559 360 [15, 14, 16, 17, 18, 16, 15, 16, 15, 20, 16, 15, 17, 14, 15, 17, 17, 16, 15, 17, 16, 15, 19, 16, 15, 18, 15, 15, 16, 15, 17, 15, 21, 16, 18, 17, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 559 400 [16, 17, 16, 17, 15, 14, 15, 16, 15, 19, 15, 15, 15, 15, 17, 15, 17, 16, 15, 14, 16, 14, 15, 14, 17, 17, 19, 17, 15, 16, 16, 13, 15, 17, 17, 17, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 461
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 559 440 [16, 16, 17, 16, 15, 16, 16, 15, 15, 16, 16, 17, 14, 19, 15, 17, 15, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 461 * 461 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 560
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 560 0 [14, 17, 15, 17, 16, 17, 16, 17, 17, 14, 16, 17, 17, 16, 16, 15, 20, 16, 15, 15, 17, 14, 17, 18, 18, 14, 15, 15, 13, 16, 17, 16, 16, 16, 15, 18, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 560 40 [16, 16, 16, 14, 14, 16, 15, 16, 14, 16, 17, 17, 16, 15, 17, 15, 17, 15, 15, 18, 15, 15, 20, 16, 15, 16, 14, 14, 16, 19, 17, 15, 14, 16, 15, 16, 14, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 560 80 [15, 15, 15, 18, 16, 17, 16, 15, 17, 16, 18, 16, 18, 16, 18, 15, 14, 15, 16, 14, 15, 15, 16, 18, 14, 15, 15, 15, 16, 15, 15, 14, 16, 15, 16, 17, 14, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 560 120 [17, 15, 16, 15, 16, 15, 16, 15, 14, 15, 16, 15, 15, 14, 15, 15, 15, 15, 17, 15, 14, 15, 16, 14, 16, 15, 16, 16, 16, 15, 15, 18, 15, 17, 16, 15, 15, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 560 160 [14, 17, 16, 15, 15, 16, 16, 18, 15, 17, 14, 14, 17, 16, 17, 15, 14, 16, 16, 16, 15, 15, 15, 15, 14, 17, 15, 15, 15, 16, 17, 16, 16, 16, 16, 18, 18, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 560 200 [16, 16, 17, 15, 15, 16, 15, 16, 16, 16, 16, 16, 16, 17, 17, 15, 15, 16, 18, 17, 16, 15, 18, 14, 17, 17, 15, 14, 16, 16, 20, 15, 15, 15, 16, 17, 14, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 560 240 [15, 15, 16, 15, 16, 16, 15, 15, 15, 15, 14, 18, 16, 16, 16, 16, 15, 16, 18, 16, 14, 15, 16, 15, 16, 16, 17, 16, 17, 14, 18, 17, 16, 16, 16, 16, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 560 280 [14, 16, 15, 18, 15, 15, 16, 18, 16, 17, 16, 16, 15, 16, 15, 17, 15, 17, 15, 13, 16, 15, 15, 15, 16, 14, 15, 15, 17, 15, 16, 14, 20, 16, 16, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 560 320 [15, 18, 14, 16, 14, 15, 16, 17, 16, 16, 14, 17, 15, 15, 18, 16, 17, 17, 17, 15, 18, 16, 15, 16, 17, 14, 18, 16, 14, 15, 15, 14, 16, 16, 16, 16, 15, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 560 360 [15, 15, 16, 14, 15, 17, 17, 15, 18, 16, 14, 15, 16, 18, 15, 19, 16, 15, 15, 16, 16, 15, 15, 15, 17, 18, 15, 15, 16, 15, 16, 17, 16, 15, 17, 17, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 560 400 [17, 16, 15, 16, 16, 18, 14, 16, 15, 16, 15, 16, 16, 19, 17, 15, 15, 15, 15, 15, 17, 15, 15, 15, 15, 17, 15, 16, 16, 15, 13, 14, 16, 15, 14, 15, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 460
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 560 440 [19, 18, 15, 16, 15, 18, 16, 14, 16, 16, 15, 19, 18, 16, 15, 18, 20, 19, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 460 * 460 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 561
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 561 0 [23, 16, 15, 16, 15, 15, 13, 17, 18, 15, 15, 16, 15, 16, 16, 16, 15, 16, 14, 15, 16, 16, 17, 16, 16, 16, 14, 17, 16, 15, 15, 18, 16, 16, 15, 16, 15, 15, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 561 40 [17, 16, 16, 18, 16, 20, 15, 16, 16, 16, 15, 16, 15, 15, 15, 14, 16, 15, 15, 15, 16, 15, 16, 17, 14, 16, 19, 15, 14, 16, 14, 16, 18, 15, 17, 17, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 561 80 [18, 18, 16, 15, 18, 18, 16, 17, 14, 16, 15, 16, 16, 17, 15, 16, 17, 16, 15, 16, 16, 17, 16, 18, 16, 14, 16, 15, 17, 17, 14, 18, 17, 16, 17, 15, 13, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 561 120 [15, 18, 14, 15, 15, 17, 17, 15, 14, 16, 16, 15, 14, 15, 15, 16, 16, 19, 16, 15, 15, 17, 17, 16, 15, 17, 16, 17, 15, 17, 17, 15, 17, 15, 18, 16, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 561 160 [16, 16, 19, 17, 16, 18, 14, 16, 18, 16, 16, 15, 16, 15, 13, 16, 17, 17, 16, 15, 15, 15, 15, 16, 16, 16, 15, 15, 15, 14, 15, 17, 15, 19, 16, 16, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 561 200 [14, 17, 16, 20, 16, 18, 17, 20, 16, 18, 16, 17, 16, 15, 15, 17, 18, 15, 15, 17, 15, 15, 16, 16, 15, 16, 17, 15, 16, 15, 18, 16, 16, 16, 15, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 561 240 [14, 15, 15, 15, 16, 18, 15, 15, 14, 15, 16, 16, 15, 15, 18, 17, 15, 17, 15, 17, 14, 17, 16, 15, 17, 16, 18, 18, 15, 18, 16, 15, 18, 15, 15, 16, 18, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 561 280 [18, 17, 15, 16, 20, 15, 17, 14, 18, 17, 17, 17, 15, 15, 15, 15, 15, 16, 16, 15, 18, 17, 16, 16, 16, 15, 16, 15, 15, 17, 16, 16, 16, 16, 16, 18, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 561 320 [16, 15, 15, 17, 17, 16, 16, 16, 16, 16, 15, 15, 14, 16, 15, 16, 17, 15, 16, 16, 14, 16, 16, 18, 15, 15, 17, 17, 16, 13, 14, 17, 15, 15, 18, 14, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 561 360 [14, 17, 14, 15, 14, 15, 14, 16, 17, 14, 16, 15, 14, 16, 17, 14, 15, 16, 16, 15, 15, 18, 14, 14, 18, 17, 16, 15, 14, 14, 16, 15, 16, 16, 17, 15, 15, 17, 13, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 561 400 [14, 15, 16, 16, 15, 15, 17, 15, 15, 16, 18, 16, 16, 17, 17, 16, 15, 16, 14, 16, 15, 14, 16, 15, 16, 15, 17, 15, 16, 15, 15, 16, 16, 16, 15, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 458
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 561 440 [16, 15, 18, 15, 16, 16, 15, 18, 18, 15, 17, 15, 16, 14, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 458 * 458 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 562
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 562 0 [17, 14, 15, 15, 18, 16, 17, 17, 15, 17, 15, 14, 17, 17, 16, 18, 15, 18, 18, 16, 15, 15, 15, 16, 17, 15, 16, 19, 14, 15, 16, 17, 17, 20, 14, 17, 15, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 562 40 [14, 16, 15, 16, 16, 18, 17, 16, 15, 15, 17, 17, 15, 16, 15, 15, 15, 16, 16, 16, 16, 20, 14, 17, 16, 15, 15, 15, 16, 17, 15, 15, 15, 15, 17, 15, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 562 80 [15, 14, 15, 15, 15, 16, 17, 17, 16, 15, 15, 16, 16, 16, 15, 16, 18, 16, 14, 16, 15, 16, 14, 17, 16, 15, 16, 16, 14, 14, 15, 15, 15, 15, 16, 16, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 562 120 [15, 15, 17, 15, 17, 16, 16, 16, 17, 16, 16, 14, 15, 16, 15, 15, 16, 16, 15, 16, 16, 16, 16, 15, 16, 16, 16, 17, 16, 18, 14, 17, 17, 15, 16, 14, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 562 160 [15, 17, 17, 14, 16, 15, 16, 17, 16, 16, 15, 20, 15, 16, 15, 17, 16, 15, 15, 17, 17, 17, 14, 17, 14, 16, 15, 15, 13, 15, 17, 15, 15, 16, 15, 18, 15, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 562 200 [16, 15, 15, 16, 16, 18, 17, 16, 17, 17, 21, 15, 14, 15, 14, 15, 19, 17, 16, 16, 15, 16, 15, 15, 16, 16, 22, 16, 14, 16, 14, 15, 16, 15, 16, 16, 20, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 562 240 [19, 20, 15, 15, 16, 16, 15, 16, 17, 14, 18, 17, 15, 17, 17, 17, 16, 15, 15, 17, 18, 15, 16, 15, 16, 15, 15, 14, 16, 14, 16, 15, 15, 16, 14, 15, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 562 280 [18, 14, 16, 15, 17, 15, 17, 16, 18, 14, 15, 16, 15, 15, 16, 15, 20, 15, 15, 15, 17, 15, 15, 17, 15, 16, 15, 15, 15, 18, 15, 14, 15, 16, 16, 16, 18, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 562 320 [15, 16, 15, 16, 15, 15, 16, 15, 14, 15, 16, 15, 15, 14, 18, 16, 17, 16, 15, 16, 17, 16, 19, 15, 16, 14, 16, 17, 15, 18, 16, 16, 15, 16, 17, 14, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 562 360 [16, 14, 16, 16, 16, 15, 17, 16, 18, 15, 17, 17, 16, 16, 17, 17, 16, 15, 15, 18, 14, 17, 16, 16, 15, 15, 16, 15, 16, 16, 15, 14, 17, 16, 16, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 562 400 [16, 14, 16, 16, 15, 16, 14, 14, 17, 17, 17, 17, 19, 14, 16, 17, 16, 15, 16, 15, 16, 16, 13, 15, 17, 15, 17, 18, 15, 18, 15, 16, 17, 16, 16, 16, 18, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 457
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 562 440 [17, 13, 16, 16, 16, 17, 16, 15, 15, 15, 15, 15, 16, 18, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 457 * 457 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 563
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 563 0 [21, 17, 18, 17, 18, 15, 17, 15, 16, 16, 14, 15, 16, 13, 16, 15, 16, 17, 16, 15, 17, 15, 14, 17, 14, 15, 16, 15, 15, 16, 14, 16, 20, 14, 16, 15, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 563 40 [14, 16, 17, 16, 16, 15, 18, 19, 16, 15, 17, 15, 15, 17, 18, 16, 14, 19, 16, 16, 16, 15, 17, 16, 17, 15, 14, 15, 17, 16, 17, 16, 18, 18, 14, 17, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 563 80 [18, 15, 16, 15, 18, 16, 16, 15, 14, 14, 18, 20, 14, 16, 15, 17, 15, 15, 16, 15, 16, 14, 14, 18, 18, 16, 16, 16, 15, 15, 16, 17, 17, 15, 17, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 563 120 [15, 15, 16, 17, 16, 15, 15, 15, 15, 15, 15, 19, 16, 16, 16, 14, 16, 15, 16, 16, 17, 15, 15, 15, 14, 16, 15, 15, 17, 17, 15, 16, 14, 16, 17, 15, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 563 160 [16, 13, 15, 15, 15, 15, 15, 16, 17, 15, 14, 14, 15, 17, 17, 17, 17, 17, 15, 18, 16, 16, 17, 15, 17, 15, 15, 16, 14, 16, 17, 15, 16, 15, 16, 14, 14, 19, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 563 200 [16, 15, 16, 16, 19, 16, 16, 15, 14, 16, 14, 16, 16, 16, 18, 17, 15, 17, 16, 15, 16, 16, 14, 15, 16, 14, 18, 17, 17, 15, 17, 14, 14, 15, 15, 17, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 563 240 [16, 16, 16, 17, 15, 16, 16, 17, 16, 15, 15, 17, 15, 18, 15, 16, 15, 15, 18, 16, 17, 18, 16, 15, 15, 14, 16, 15, 15, 15, 15, 15, 16, 15, 17, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 563 280 [15, 17, 18, 15, 18, 19, 16, 17, 15, 18, 16, 17, 14, 17, 16, 15, 16, 15, 19, 16, 17, 16, 15, 16, 16, 16, 18, 16, 17, 17, 16, 17, 15, 15, 16, 15, 17, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 563 320 [14, 15, 16, 16, 15, 15, 15, 15, 15, 17, 15, 15, 15, 16, 16, 15, 15, 16, 16, 15, 15, 15, 15, 16, 15, 16, 14, 15, 17, 15, 15, 16, 16, 15, 17, 18, 16, 14, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 563 360 [14, 15, 16, 18, 15, 17, 16, 16, 16, 18, 17, 15, 16, 18, 15, 15, 16, 16, 16, 17, 17, 16, 15, 15, 16, 16, 15, 17, 15, 17, 16, 14, 16, 16, 14, 18, 14, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 563 400 [16, 15, 15, 17, 18, 15, 15, 15, 15, 15, 14, 15, 14, 17, 14, 15, 17, 16, 15, 17, 15, 22, 15, 19, 20, 16, 16, 17, 17, 14, 15, 17, 17, 16, 16, 15, 17, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 456
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 563 440 [14, 16, 16, 15, 18, 15, 16, 16, 15, 15, 14, 14, 14, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 456 * 456 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
