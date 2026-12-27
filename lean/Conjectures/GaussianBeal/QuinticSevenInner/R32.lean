import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL32 : List Nat := [519, 520, 521, 522, 523, 524, 525, 526, 527]

set_option maxHeartbeats 0 in
theorem rowsOK32 : ∀ t ∈ rowsL32, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 519
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 0 [16, 14, 16, 15, 16, 16, 15, 17, 16, 14, 15, 17, 18, 15, 18, 15, 15, 16, 15, 15, 16, 15, 15, 17, 15, 16, 16, 17, 15, 17, 15, 15, 15, 15, 15, 15, 15, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 40 [17, 15, 16, 17, 17, 16, 18, 21, 16, 16, 16, 15, 15, 15, 17, 15, 16, 18, 14, 18, 15, 15, 15, 15, 15, 16, 15, 16, 15, 17, 15, 16, 16, 15, 14, 18, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 80 [15, 15, 15, 16, 16, 18, 14, 15, 15, 15, 14, 15, 13, 14, 15, 20, 14, 15, 15, 16, 16, 17, 14, 14, 17, 16, 17, 16, 15, 16, 17, 22, 14, 14, 15, 16, 15, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 120 [17, 16, 17, 18, 15, 15, 16, 17, 15, 15, 16, 16, 16, 16, 18, 18, 15, 16, 17, 14, 15, 16, 16, 15, 15, 16, 17, 18, 17, 16, 14, 16, 17, 16, 18, 16, 17, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 160 [15, 15, 14, 16, 14, 15, 15, 15, 18, 15, 16, 14, 16, 16, 14, 15, 17, 16, 18, 16, 14, 14, 16, 16, 15, 15, 16, 15, 16, 16, 17, 16, 15, 17, 15, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 200 [16, 15, 14, 15, 14, 16, 16, 16, 15, 16, 17, 15, 15, 15, 16, 15, 15, 17, 15, 15, 17, 16, 14, 16, 14, 18, 15, 14, 16, 17, 18, 15, 16, 16, 15, 13, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 240 [18, 15, 15, 13, 15, 18, 16, 15, 15, 18, 15, 15, 16, 14, 15, 19, 16, 14, 16, 17, 15, 17, 16, 16, 16, 15, 17, 15, 16, 15, 15, 17, 15, 14, 14, 17, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 280 [15, 17, 15, 18, 16, 15, 17, 17, 14, 16, 15, 16, 15, 18, 17, 20, 14, 18, 19, 15, 18, 17, 17, 16, 14, 16, 16, 16, 16, 16, 19, 17, 16, 16, 14, 15, 16, 17, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 320 [16, 16, 16, 16, 16, 14, 20, 17, 15, 14, 15, 15, 16, 17, 15, 15, 17, 14, 18, 15, 16, 15, 14, 16, 16, 16, 15, 16, 16, 16, 17, 16, 15, 17, 16, 16, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 360 [15, 17, 15, 16, 18, 16, 16, 16, 17, 15, 19, 15, 18, 15, 14, 17, 15, 17, 15, 16, 16, 16, 16, 15, 17, 14, 15, 14, 17, 17, 18, 18, 15, 14, 15, 13, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 400 [18, 16, 16, 18, 16, 16, 18, 14, 16, 16, 15, 15, 15, 16, 16, 18, 17, 16, 13, 16, 17, 17, 16, 19, 15, 17, 16, 15, 15, 15, 17, 16, 15, 16, 17, 15, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 519 440 [16, 15, 15, 15, 16, 15, 14, 14, 15, 16, 18, 15, 16, 14, 16, 17, 18, 15, 16, 14, 19, 16, 16, 15, 15, 17, 17, 16, 14, 17, 15, 14, 18, 16, 15, 22, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 505
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 519 480 [16, 18, 15, 18, 16, 16, 15, 16, 16, 16, 16, 18, 15, 15, 17, 17, 14, 18, 15, 17, 15, 18, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 505 * 505 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 520
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 0 [16, 17, 17, 15, 18, 17, 14, 15, 15, 17, 17, 18, 15, 15, 16, 15, 17, 23, 15, 15, 15, 14, 16, 16, 16, 15, 15, 16, 15, 18, 17, 15, 15, 19, 19, 18, 18, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 40 [17, 15, 16, 15, 15, 16, 15, 16, 16, 15, 18, 14, 15, 16, 18, 14, 15, 15, 15, 18, 15, 18, 17, 13, 17, 16, 14, 15, 16, 16, 18, 16, 15, 15, 14, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 80 [16, 16, 14, 15, 16, 15, 16, 15, 18, 18, 17, 21, 15, 17, 18, 17, 16, 15, 19, 17, 17, 16, 15, 15, 15, 17, 16, 21, 18, 14, 14, 17, 15, 15, 17, 16, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 120 [14, 16, 15, 18, 16, 15, 17, 15, 18, 15, 16, 16, 14, 15, 14, 15, 15, 15, 19, 20, 16, 16, 15, 16, 16, 15, 15, 17, 16, 16, 17, 16, 14, 14, 16, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 160 [16, 15, 14, 16, 15, 15, 18, 19, 16, 16, 15, 16, 19, 15, 16, 15, 14, 14, 16, 16, 15, 14, 16, 15, 16, 14, 14, 17, 16, 15, 15, 16, 18, 14, 17, 15, 16, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 200 [17, 17, 15, 15, 15, 17, 17, 17, 16, 15, 16, 15, 17, 14, 15, 16, 14, 14, 19, 15, 18, 17, 16, 15, 14, 16, 16, 16, 17, 16, 15, 15, 14, 16, 15, 16, 15, 18, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 240 [19, 14, 14, 15, 16, 17, 15, 15, 15, 19, 15, 14, 15, 15, 16, 17, 19, 14, 15, 17, 15, 16, 15, 19, 14, 17, 15, 18, 18, 15, 15, 18, 17, 17, 14, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 280 [15, 16, 17, 15, 15, 14, 15, 15, 21, 15, 15, 18, 15, 17, 20, 16, 16, 17, 16, 15, 16, 15, 15, 15, 16, 16, 17, 15, 14, 15, 16, 15, 16, 14, 16, 16, 17, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 320 [21, 15, 19, 15, 17, 14, 14, 15, 17, 17, 15, 18, 15, 16, 17, 17, 15, 17, 16, 15, 16, 14, 16, 16, 16, 14, 15, 15, 17, 15, 16, 16, 16, 14, 15, 16, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 360 [18, 15, 15, 15, 14, 15, 18, 17, 14, 15, 15, 15, 15, 17, 17, 15, 15, 16, 15, 16, 16, 16, 19, 16, 14, 18, 14, 14, 17, 16, 15, 17, 15, 16, 15, 17, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 400 [15, 14, 18, 16, 17, 18, 16, 14, 16, 15, 17, 15, 17, 17, 15, 14, 16, 16, 17, 17, 16, 16, 15, 16, 16, 13, 17, 16, 18, 14, 15, 15, 17, 16, 14, 17, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 520 440 [20, 15, 15, 16, 16, 18, 15, 15, 14, 16, 14, 19, 17, 19, 18, 17, 17, 17, 14, 17, 16, 15, 16, 18, 18, 15, 16, 15, 16, 15, 17, 16, 17, 16, 16, 18, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 504
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 520 480 [16, 16, 16, 18, 15, 15, 14, 16, 16, 16, 13, 15, 17, 20, 16, 18, 14, 15, 15, 17, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 504 * 504 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 521
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 0 [17, 15, 14, 15, 15, 18, 16, 16, 18, 15, 14, 15, 16, 15, 16, 17, 16, 15, 17, 13, 15, 18, 15, 14, 15, 16, 16, 15, 16, 15, 16, 15, 15, 18, 16, 16, 18, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 40 [16, 14, 17, 15, 15, 16, 17, 15, 16, 16, 15, 15, 15, 14, 16, 16, 17, 18, 17, 16, 16, 17, 14, 16, 14, 13, 18, 18, 15, 16, 15, 15, 16, 16, 16, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 80 [17, 15, 18, 18, 16, 15, 15, 16, 15, 16, 14, 17, 15, 16, 16, 16, 15, 18, 14, 15, 15, 17, 14, 14, 15, 15, 17, 15, 15, 16, 17, 15, 17, 14, 16, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 120 [14, 17, 14, 16, 16, 15, 15, 15, 17, 17, 15, 17, 15, 17, 16, 13, 14, 20, 14, 17, 16, 15, 17, 15, 16, 14, 15, 17, 16, 15, 18, 15, 15, 15, 16, 16, 17, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 160 [20, 18, 15, 17, 14, 16, 18, 17, 16, 16, 16, 17, 16, 16, 16, 16, 16, 17, 15, 17, 15, 16, 15, 17, 18, 15, 16, 15, 15, 18, 14, 14, 14, 17, 15, 16, 14, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 200 [16, 17, 14, 16, 16, 15, 16, 15, 17, 16, 18, 18, 16, 17, 16, 15, 16, 15, 15, 14, 17, 16, 18, 17, 14, 15, 19, 16, 16, 15, 14, 16, 19, 17, 14, 16, 18, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 240 [15, 14, 17, 15, 17, 14, 14, 14, 14, 16, 17, 17, 15, 16, 16, 15, 16, 14, 17, 16, 15, 15, 16, 16, 16, 18, 16, 15, 15, 15, 17, 15, 15, 15, 15, 16, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 280 [19, 15, 13, 16, 15, 16, 16, 18, 16, 16, 18, 15, 17, 16, 18, 17, 14, 15, 15, 17, 15, 14, 15, 14, 16, 17, 16, 14, 15, 15, 14, 16, 15, 22, 15, 16, 16, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 320 [17, 16, 16, 18, 16, 15, 17, 16, 15, 17, 16, 16, 15, 16, 17, 16, 15, 15, 17, 16, 15, 15, 17, 15, 16, 15, 17, 16, 16, 15, 15, 16, 15, 19, 16, 16, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 360 [18, 15, 14, 15, 18, 17, 20, 16, 16, 16, 15, 16, 15, 16, 17, 16, 17, 15, 16, 16, 15, 16, 15, 18, 16, 15, 15, 16, 15, 16, 16, 18, 16, 16, 16, 16, 17, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 400 [15, 19, 16, 17, 15, 16, 16, 15, 14, 15, 16, 14, 15, 15, 16, 16, 18, 17, 16, 14, 16, 16, 16, 15, 16, 16, 15, 15, 15, 15, 15, 15, 16, 16, 15, 17, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 521 440 [14, 15, 15, 15, 15, 16, 16, 16, 15, 16, 14, 16, 19, 15, 15, 16, 17, 15, 15, 14, 16, 16, 16, 15, 19, 14, 15, 18, 15, 15, 17, 16, 15, 17, 16, 15, 20, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 503
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 521 480 [17, 16, 17, 16, 16, 15, 14, 17, 16, 16, 15, 15, 17, 15, 16, 16, 15, 14, 16, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 503 * 503 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 522
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 0 [15, 16, 17, 15, 16, 16, 17, 19, 15, 17, 17, 15, 15, 15, 17, 15, 15, 17, 14, 15, 15, 16, 17, 17, 15, 15, 15, 15, 15, 14, 16, 15, 18, 15, 15, 17, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 40 [15, 15, 15, 15, 17, 14, 15, 16, 15, 16, 15, 15, 15, 16, 17, 16, 16, 17, 18, 16, 16, 17, 15, 15, 19, 18, 16, 16, 19, 14, 15, 18, 19, 14, 16, 17, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 80 [16, 15, 15, 16, 19, 15, 15, 15, 14, 16, 15, 16, 16, 20, 16, 15, 17, 17, 15, 17, 17, 17, 17, 15, 16, 15, 14, 16, 15, 15, 15, 16, 19, 15, 15, 17, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 120 [14, 14, 16, 17, 14, 16, 15, 17, 16, 23, 14, 15, 19, 17, 16, 16, 15, 15, 14, 16, 14, 16, 18, 15, 15, 18, 16, 15, 16, 14, 16, 16, 15, 16, 17, 17, 14, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 160 [16, 16, 16, 15, 15, 16, 16, 14, 17, 18, 16, 17, 15, 16, 15, 15, 15, 15, 16, 17, 15, 15, 15, 16, 15, 14, 14, 17, 16, 15, 15, 16, 16, 16, 15, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 200 [16, 15, 16, 17, 16, 16, 19, 15, 16, 15, 15, 16, 15, 15, 17, 15, 17, 14, 16, 16, 15, 16, 17, 17, 16, 15, 14, 18, 15, 15, 14, 20, 15, 18, 16, 15, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 240 [16, 18, 15, 15, 17, 16, 14, 15, 18, 16, 17, 14, 16, 14, 17, 15, 17, 15, 14, 14, 16, 18, 18, 16, 16, 16, 17, 18, 15, 17, 16, 16, 17, 18, 16, 16, 16, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 280 [16, 15, 16, 16, 16, 14, 16, 15, 15, 14, 16, 15, 14, 14, 16, 16, 15, 15, 17, 17, 15, 16, 15, 14, 15, 16, 18, 19, 15, 17, 17, 15, 16, 16, 14, 18, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 320 [16, 16, 15, 13, 17, 16, 18, 16, 16, 16, 17, 15, 16, 17, 16, 15, 18, 15, 15, 16, 17, 15, 15, 17, 18, 17, 16, 14, 14, 15, 15, 15, 15, 15, 15, 17, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 360 [15, 16, 15, 15, 14, 14, 16, 15, 14, 16, 15, 17, 16, 16, 14, 17, 15, 15, 16, 17, 15, 17, 17, 18, 14, 17, 15, 15, 16, 18, 15, 14, 15, 15, 17, 19, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 400 [18, 17, 16, 15, 17, 16, 17, 15, 15, 15, 18, 16, 16, 14, 15, 15, 20, 16, 15, 16, 22, 16, 19, 15, 16, 16, 17, 17, 15, 16, 16, 15, 18, 16, 16, 16, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 522 440 [15, 18, 15, 16, 16, 16, 15, 16, 18, 15, 16, 15, 17, 16, 15, 15, 16, 20, 15, 17, 15, 17, 16, 17, 16, 16, 17, 17, 17, 14, 15, 17, 15, 16, 16, 15, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 502
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 522 480 [14, 14, 16, 16, 16, 15, 15, 14, 15, 15, 15, 15, 15, 16, 16, 18, 17, 18, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 502 * 502 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 523
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 0 [17, 16, 17, 14, 17, 16, 17, 14, 18, 15, 17, 15, 15, 16, 15, 15, 15, 18, 15, 18, 15, 15, 15, 16, 16, 15, 16, 15, 18, 16, 15, 15, 17, 16, 16, 15, 16, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 40 [15, 18, 17, 17, 18, 15, 16, 14, 17, 15, 16, 16, 15, 15, 15, 17, 16, 16, 19, 16, 15, 14, 16, 18, 15, 19, 17, 18, 16, 16, 17, 17, 16, 15, 16, 16, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 80 [17, 15, 19, 15, 13, 16, 17, 13, 18, 16, 16, 15, 16, 17, 17, 17, 15, 17, 15, 17, 16, 17, 15, 17, 17, 16, 14, 15, 17, 16, 16, 18, 17, 18, 18, 14, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 120 [15, 17, 15, 18, 15, 17, 18, 16, 17, 19, 16, 19, 16, 16, 14, 15, 15, 14, 16, 17, 19, 16, 16, 15, 16, 18, 18, 16, 14, 15, 15, 15, 16, 15, 15, 16, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 160 [15, 16, 15, 20, 16, 15, 16, 16, 15, 15, 17, 14, 16, 18, 17, 16, 17, 16, 16, 16, 13, 17, 15, 16, 16, 16, 15, 15, 15, 16, 15, 15, 16, 16, 15, 15, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 200 [15, 16, 16, 18, 18, 19, 16, 17, 15, 13, 15, 17, 16, 14, 17, 17, 16, 16, 14, 14, 15, 14, 14, 16, 16, 16, 15, 17, 17, 15, 14, 14, 17, 16, 17, 17, 15, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 240 [17, 14, 17, 16, 19, 19, 16, 16, 15, 17, 16, 14, 15, 16, 16, 15, 14, 16, 15, 15, 15, 17, 17, 17, 17, 17, 15, 16, 18, 20, 13, 16, 16, 15, 16, 14, 15, 16, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 280 [14, 15, 18, 15, 17, 15, 16, 15, 18, 17, 15, 16, 17, 14, 15, 16, 14, 16, 15, 16, 15, 16, 15, 16, 16, 15, 17, 17, 14, 17, 15, 18, 16, 15, 15, 16, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 320 [15, 16, 15, 15, 16, 14, 17, 15, 18, 17, 16, 13, 16, 16, 16, 15, 14, 16, 17, 18, 14, 18, 16, 15, 16, 19, 16, 16, 16, 16, 16, 13, 14, 17, 15, 15, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 360 [16, 15, 18, 15, 16, 15, 15, 17, 17, 16, 16, 16, 17, 16, 16, 15, 16, 15, 14, 16, 15, 14, 16, 15, 16, 18, 15, 16, 16, 17, 16, 13, 14, 17, 16, 17, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 400 [16, 15, 15, 16, 14, 16, 17, 16, 15, 14, 16, 14, 17, 20, 16, 16, 15, 16, 15, 16, 14, 16, 16, 16, 14, 15, 16, 16, 16, 15, 17, 16, 16, 16, 17, 14, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 523 440 [18, 23, 18, 15, 16, 16, 15, 14, 16, 15, 15, 16, 15, 15, 15, 18, 16, 15, 14, 17, 17, 16, 15, 16, 17, 16, 18, 17, 14, 16, 16, 17, 15, 15, 16, 15, 18, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 501
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 523 480 [16, 16, 16, 16, 17, 15, 14, 16, 15, 18, 14, 16, 16, 16, 16, 17, 14, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 501 * 501 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 524
    intro y hy hN
    by_cases h0 : y < 7
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 524 0 [18, 18, 18, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h7 : y < 8
    · obtain rfl : y = 7 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h8 : y < 48
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 8 [17, 15, 15, 16, 16, 17, 15, 16, 20, 16, 15, 15, 15, 15, 16, 15, 17, 15, 16, 15, 17, 16, 15, 15, 15, 16, 26, 14, 16, 16, 15, 19, 15, 14, 15, 15, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h48 : y < 88
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 48 [18, 15, 15, 17, 16, 15, 18, 15, 16, 15, 15, 16, 15, 16, 17, 15, 16, 15, 16, 15, 16, 15, 15, 16, 16, 16, 16, 15, 16, 15, 16, 17, 16, 16, 16, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h88 : y < 128
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 88 [17, 16, 15, 15, 15, 18, 15, 15, 14, 15, 19, 16, 16, 14, 15, 16, 15, 17, 17, 18, 17, 17, 15, 14, 18, 17, 18, 17, 18, 18, 17, 16, 16, 17, 19, 16, 17, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h128 : y < 168
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 128 [15, 15, 15, 16, 16, 14, 18, 16, 15, 15, 16, 16, 15, 17, 15, 16, 17, 15, 16, 15, 15, 15, 15, 16, 15, 16, 15, 15, 15, 15, 15, 15, 14, 16, 16, 16, 14, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h168 : y < 208
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 168 [16, 14, 16, 14, 13, 17, 16, 16, 16, 16, 16, 15, 14, 17, 16, 16, 17, 15, 20, 15, 16, 16, 15, 16, 16, 18, 19, 15, 14, 15, 15, 17, 16, 16, 16, 15, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h208 : y < 248
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 208 [18, 15, 14, 16, 14, 15, 16, 16, 17, 16, 16, 15, 15, 14, 14, 16, 16, 16, 16, 16, 19, 17, 15, 14, 16, 14, 18, 15, 16, 15, 18, 17, 14, 17, 16, 16, 18, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h248 : y < 288
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 248 [17, 15, 16, 16, 18, 14, 16, 14, 15, 14, 14, 16, 15, 15, 16, 14, 15, 15, 16, 16, 14, 15, 14, 16, 15, 15, 15, 17, 15, 16, 16, 16, 16, 14, 15, 16, 15, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h288 : y < 328
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 288 [17, 16, 15, 14, 15, 14, 15, 17, 17, 17, 17, 17, 16, 16, 15, 16, 16, 16, 16, 17, 14, 15, 16, 17, 15, 16, 15, 19, 15, 16, 16, 14, 16, 15, 16, 16, 15, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h328 : y < 368
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 328 [16, 15, 15, 14, 15, 17, 14, 16, 15, 13, 17, 16, 14, 14, 16, 14, 16, 16, 16, 15, 19, 17, 15, 17, 14, 18, 18, 15, 17, 15, 16, 15, 15, 15, 18, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h368 : y < 408
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 368 [17, 16, 13, 16, 15, 16, 17, 19, 18, 17, 16, 16, 13, 16, 16, 16, 17, 18, 16, 15, 16, 16, 14, 15, 15, 16, 16, 16, 18, 15, 16, 16, 15, 15, 14, 19, 17, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h408 : y < 448
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 408 [16, 16, 18, 16, 15, 14, 16, 20, 15, 16, 16, 16, 15, 15, 17, 16, 14, 18, 17, 19, 16, 16, 15, 14, 15, 16, 15, 15, 17, 18, 15, 19, 14, 16, 16, 15, 16, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h448 : y < 488
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 524 448 [16, 17, 15, 15, 16, 16, 14, 17, 15, 17, 16, 16, 18, 20, 19, 13, 16, 15, 15, 17, 15, 17, 16, 17, 15, 14, 15, 17, 16, 14, 16, 16, 17, 16, 16, 18, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h488 : y < 500
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 524 488 [16, 17, 17, 17, 15, 18, 15, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 500 * 500 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 525
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 0 [18, 16, 16, 16, 13, 17, 17, 16, 15, 15, 18, 17, 17, 14, 15, 15, 16, 15, 14, 15, 16, 17, 17, 15, 20, 14, 16, 18, 16, 18, 15, 14, 17, 15, 15, 17, 13, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 40 [15, 15, 15, 18, 15, 16, 14, 15, 15, 15, 15, 16, 16, 16, 16, 15, 16, 14, 17, 16, 16, 16, 17, 15, 15, 13, 15, 15, 15, 16, 15, 15, 16, 15, 15, 16, 16, 15, 21, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 80 [17, 17, 14, 14, 19, 14, 14, 17, 15, 16, 15, 15, 16, 16, 18, 15, 17, 15, 14, 16, 14, 14, 16, 15, 17, 15, 19, 16, 15, 15, 15, 18, 18, 16, 19, 16, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 120 [15, 17, 15, 15, 16, 17, 16, 15, 17, 15, 17, 15, 16, 16, 15, 14, 15, 15, 15, 16, 16, 17, 17, 16, 16, 16, 15, 15, 19, 14, 18, 15, 16, 15, 16, 18, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 160 [15, 15, 16, 14, 15, 15, 15, 16, 15, 16, 14, 15, 18, 18, 15, 17, 15, 15, 15, 14, 15, 17, 16, 17, 15, 15, 16, 17, 17, 17, 16, 23, 17, 15, 16, 15, 14, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 200 [15, 16, 15, 16, 15, 15, 17, 15, 15, 16, 15, 16, 16, 14, 16, 14, 17, 15, 16, 14, 15, 17, 15, 15, 17, 16, 15, 17, 16, 14, 16, 15, 15, 16, 16, 17, 15, 15, 20, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 240 [15, 16, 19, 17, 17, 19, 16, 15, 16, 16, 16, 16, 16, 16, 15, 17, 14, 15, 19, 17, 16, 16, 18, 14, 16, 15, 15, 16, 15, 17, 14, 17, 18, 16, 14, 14, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 280 [15, 15, 17, 17, 15, 18, 16, 19, 15, 16, 14, 14, 14, 15, 19, 15, 18, 15, 17, 19, 16, 15, 16, 15, 22, 14, 15, 16, 16, 15, 16, 15, 16, 16, 15, 16, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 320 [18, 17, 16, 16, 15, 17, 18, 16, 16, 15, 16, 17, 15, 15, 16, 16, 16, 16, 16, 16, 16, 14, 20, 18, 17, 15, 17, 15, 16, 17, 16, 16, 15, 16, 14, 19, 17, 19, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 360 [18, 16, 14, 16, 17, 14, 14, 17, 17, 17, 17, 18, 15, 15, 18, 16, 15, 15, 17, 15, 15, 18, 16, 15, 15, 15, 17, 15, 18, 17, 15, 15, 15, 15, 16, 17, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 400 [13, 17, 14, 14, 16, 15, 15, 16, 17, 15, 20, 18, 15, 15, 15, 16, 15, 15, 18, 15, 16, 15, 16, 14, 15, 17, 15, 14, 19, 17, 17, 15, 18, 21, 16, 17, 17, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 525 440 [14, 16, 15, 16, 16, 16, 15, 15, 15, 15, 16, 15, 16, 17, 18, 16, 15, 16, 15, 19, 15, 15, 15, 14, 15, 16, 15, 15, 19, 16, 16, 22, 16, 18, 16, 14, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 499
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 525 480 [15, 16, 17, 16, 14, 19, 16, 16, 15, 16, 18, 16, 16, 16, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 499 * 499 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 526
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 0 [18, 15, 15, 15, 14, 15, 17, 14, 17, 16, 15, 15, 16, 16, 15, 15, 15, 16, 15, 15, 20, 15, 15, 16, 16, 15, 16, 16, 17, 15, 15, 19, 16, 15, 17, 17, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 40 [15, 15, 15, 16, 15, 15, 18, 16, 16, 15, 16, 15, 15, 19, 15, 18, 14, 17, 16, 14, 15, 16, 15, 16, 15, 15, 17, 17, 15, 15, 17, 16, 15, 15, 15, 15, 14, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 80 [15, 17, 14, 17, 16, 18, 17, 17, 18, 16, 18, 18, 16, 17, 15, 16, 14, 16, 16, 15, 17, 16, 15, 16, 16, 14, 15, 15, 16, 18, 18, 14, 17, 17, 15, 14, 19, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 120 [14, 16, 17, 14, 14, 17, 18, 15, 16, 15, 16, 16, 16, 15, 17, 16, 16, 16, 15, 15, 15, 16, 17, 17, 15, 17, 17, 14, 16, 16, 15, 17, 16, 15, 16, 14, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 160 [17, 16, 16, 15, 15, 16, 16, 14, 15, 16, 15, 16, 16, 15, 16, 17, 17, 16, 17, 16, 14, 17, 16, 16, 14, 15, 14, 17, 15, 18, 17, 14, 16, 14, 15, 16, 18, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 200 [16, 16, 15, 15, 15, 17, 18, 17, 16, 16, 16, 14, 15, 16, 17, 16, 15, 17, 14, 18, 15, 16, 18, 18, 17, 16, 15, 15, 19, 16, 14, 15, 17, 15, 16, 16, 14, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 240 [16, 14, 14, 17, 16, 15, 17, 14, 16, 15, 17, 14, 14, 15, 16, 14, 16, 15, 15, 17, 15, 16, 16, 16, 15, 17, 17, 16, 15, 18, 14, 18, 14, 16, 18, 18, 15, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 280 [17, 16, 17, 16, 16, 15, 15, 18, 15, 16, 14, 16, 19, 16, 14, 18, 14, 15, 15, 17, 14, 16, 16, 14, 15, 19, 18, 13, 15, 18, 14, 16, 15, 16, 18, 14, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 320 [16, 16, 14, 15, 16, 18, 15, 21, 15, 16, 14, 15, 21, 15, 17, 16, 16, 17, 16, 17, 14, 15, 16, 17, 16, 15, 17, 16, 16, 16, 15, 16, 16, 15, 15, 16, 14, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 360 [16, 16, 15, 17, 15, 18, 16, 15, 17, 14, 17, 17, 16, 15, 14, 16, 14, 15, 17, 17, 16, 14, 17, 16, 16, 16, 15, 18, 15, 16, 15, 15, 14, 17, 14, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 400 [17, 14, 14, 15, 15, 16, 20, 18, 17, 17, 18, 14, 15, 16, 15, 18, 16, 14, 18, 17, 16, 17, 15, 16, 16, 15, 14, 16, 14, 17, 15, 15, 16, 17, 15, 18, 18, 14, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 526 440 [15, 17, 14, 17, 15, 15, 16, 16, 15, 16, 16, 18, 14, 15, 17, 16, 15, 18, 15, 16, 16, 17, 15, 14, 15, 15, 16, 17, 14, 17, 17, 14, 14, 14, 16, 16, 19, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 498
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 526 480 [15, 17, 16, 16, 18, 14, 15, 18, 15, 16, 14, 15, 15, 18, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 498 * 498 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega
  · -- row 527
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 0 [16, 16, 17, 16, 17, 14, 16, 15, 18, 17, 15, 16, 15, 18, 15, 17, 15, 16, 14, 15, 15, 18, 15, 16, 14, 17, 18, 17, 15, 15, 16, 15, 16, 14, 16, 17, 16, 14, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 40 [17, 16, 17, 16, 16, 15, 20, 16, 15, 16, 15, 15, 14, 19, 16, 17, 15, 16, 15, 19, 15, 15, 15, 17, 14, 14, 16, 15, 15, 14, 14, 15, 16, 15, 18, 15, 20, 18, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 80 [15, 16, 15, 15, 16, 16, 18, 14, 17, 15, 16, 18, 18, 16, 16, 17, 15, 14, 17, 17, 15, 17, 14, 15, 17, 16, 16, 16, 15, 15, 17, 16, 18, 13, 15, 17, 14, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 120 [16, 15, 16, 14, 15, 14, 17, 16, 15, 15, 15, 15, 17, 18, 16, 18, 15, 16, 19, 17, 16, 16, 16, 17, 15, 16, 20, 17, 16, 18, 16, 19, 15, 16, 16, 16, 17, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 160 [16, 15, 15, 16, 14, 16, 18, 18, 16, 14, 17, 16, 15, 14, 14, 17, 17, 14, 15, 15, 15, 14, 16, 15, 14, 16, 15, 15, 16, 15, 15, 14, 14, 18, 16, 14, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 200 [18, 15, 15, 16, 15, 17, 17, 17, 18, 17, 15, 15, 16, 16, 17, 16, 16, 16, 15, 17, 14, 18, 16, 16, 16, 14, 15, 17, 17, 17, 14, 18, 16, 17, 15, 16, 14, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 240 [15, 17, 15, 20, 15, 16, 15, 15, 16, 15, 16, 16, 15, 14, 15, 16, 16, 18, 14, 16, 16, 15, 15, 15, 16, 19, 17, 19, 16, 14, 15, 16, 16, 15, 15, 15, 16, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 280 [16, 15, 17, 15, 17, 15, 17, 14, 16, 15, 16, 15, 15, 15, 16, 16, 15, 15, 17, 17, 14, 15, 15, 16, 17, 16, 16, 15, 16, 15, 15, 14, 16, 15, 15, 14, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 320 [15, 16, 18, 15, 15, 16, 16, 15, 18, 14, 16, 16, 16, 16, 16, 18, 18, 16, 15, 17, 15, 15, 15, 17, 15, 15, 17, 16, 14, 20, 16, 15, 15, 18, 18, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 360 [16, 16, 18, 15, 15, 17, 14, 15, 15, 17, 15, 17, 15, 15, 16, 13, 15, 16, 15, 16, 15, 16, 16, 16, 16, 17, 15, 18, 15, 17, 15, 17, 15, 17, 15, 16, 15, 16, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 400 [16, 15, 17, 16, 19, 16, 17, 16, 18, 15, 18, 16, 15, 15, 16, 15, 22, 14, 15, 16, 17, 14, 16, 15, 15, 18, 16, 16, 15, 16, 16, 15, 17, 16, 15, 16, 14, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 527 440 [16, 14, 15, 15, 15, 14, 16, 17, 16, 15, 16, 16, 14, 15, 15, 16, 17, 15, 18, 16, 16, 15, 17, 15, 16, 17, 16, 17, 15, 16, 17, 16, 18, 16, 21, 16, 13, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 497
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 527 480 [15, 15, 16, 16, 17, 15, 17, 15, 16, 17, 15, 16, 17, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    have h' : 497 * 497 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
    omega

end QSI
