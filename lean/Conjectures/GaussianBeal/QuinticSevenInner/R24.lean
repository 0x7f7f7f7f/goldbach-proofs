import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL24 : List Nat := [446, 447, 448, 449, 450, 451, 452, 453, 454, 455]

set_option maxHeartbeats 0 in
theorem rowsOK24 : ∀ t ∈ rowsL24, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 446
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 446 0 [14, 15, 15, 16, 18, 18, 15, 16, 16, 15, 17, 16, 16, 16, 15, 17, 16, 18, 14, 15, 15, 15, 18, 14, 15, 16, 19, 15, 15, 15, 15, 15, 16, 17, 16, 17, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 446 40 [15, 18, 14, 14, 17, 15, 14, 18, 15, 17, 16, 16, 15, 16, 18, 15, 17, 17, 15, 18, 16, 15, 16, 15, 16, 16, 18, 17, 15, 16, 15, 18, 16, 16, 15, 16, 15, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 446 80 [15, 15, 15, 14, 17, 15, 14, 17, 16, 15, 15, 14, 15, 15, 14, 15, 18, 17, 16, 15, 19, 18, 16, 15, 15, 16, 15, 15, 18, 16, 15, 16, 16, 15, 15, 19, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 446 120 [14, 15, 18, 15, 15, 18, 18, 15, 17, 17, 15, 14, 16, 16, 17, 15, 16, 15, 15, 16, 16, 15, 14, 15, 16, 17, 15, 16, 17, 15, 15, 15, 16, 14, 16, 14, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 446 160 [15, 15, 17, 16, 18, 15, 17, 14, 16, 16, 16, 17, 15, 14, 15, 16, 15, 16, 17, 16, 16, 15, 16, 16, 17, 16, 18, 16, 17, 16, 16, 15, 15, 16, 17, 15, 20, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 446 200 [17, 16, 16, 15, 16, 15, 15, 14, 15, 17, 15, 13, 16, 15, 18, 16, 15, 14, 17, 16, 15, 15, 15, 15, 16, 14, 15, 16, 15, 16, 17, 15, 17, 15, 19, 16, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 446 240 [20, 20, 15, 17, 15, 17, 18, 17, 17, 17, 14, 15, 17, 14, 15, 16, 16, 15, 17, 14, 14, 18, 17, 14, 14, 16, 15, 17, 15, 14, 17, 16, 15, 15, 16, 14, 16, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 446 280 [16, 16, 15, 15, 16, 16, 16, 15, 18, 14, 15, 19, 16, 16, 17, 17, 16, 17, 16, 15, 15, 19, 15, 17, 15, 17, 16, 18, 15, 18, 16, 15, 16, 16, 15, 16, 16, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 446 320 [20, 16, 18, 16, 16, 17, 18, 14, 16, 18, 15, 17, 16, 16, 16, 15, 16, 18, 14, 16, 15, 16, 15, 14, 17, 16, 15, 15, 15, 17, 14, 15, 18, 17, 16, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 446 360 [15, 16, 19, 16, 17, 16, 15, 16, 15, 18, 16, 17, 15, 15, 15, 20, 16, 15, 17, 15, 14, 14, 14, 19, 15, 13, 17, 16, 17, 15, 15, 18, 16, 14, 16, 15, 16, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 446 400 [15, 16, 15, 15, 20, 17, 15, 15, 14, 15, 17, 18, 17, 16, 15, 17, 18, 16, 14, 17, 15, 15, 16, 20, 15, 16, 17, 14, 18, 16, 17, 20, 15, 16, 15, 15, 16, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 447
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 446 440 [15, 16, 17, 14, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 447
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 447 0 [17, 20, 16, 15, 17, 14, 18, 14, 15, 18, 16, 15, 17, 15, 18, 17, 16, 15, 16, 15, 16, 17, 15, 17, 20, 14, 18, 15, 16, 16, 13, 17, 14, 14, 16, 16, 14, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 447 40 [15, 16, 16, 14, 17, 17, 16, 16, 15, 16, 18, 16, 16, 16, 15, 17, 15, 15, 15, 15, 19, 16, 19, 15, 17, 15, 15, 15, 15, 15, 16, 14, 16, 15, 15, 15, 15, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 447 80 [15, 16, 17, 18, 16, 15, 17, 15, 15, 15, 15, 15, 15, 14, 15, 15, 16, 16, 17, 16, 20, 13, 17, 17, 15, 16, 17, 15, 16, 15, 15, 15, 15, 16, 16, 16, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 447 120 [17, 17, 15, 17, 16, 14, 16, 15, 16, 17, 15, 15, 16, 17, 18, 17, 14, 19, 16, 15, 15, 17, 15, 16, 16, 16, 15, 14, 15, 17, 17, 16, 15, 14, 16, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 447 160 [15, 16, 17, 14, 15, 16, 15, 15, 17, 15, 15, 16, 14, 15, 16, 19, 15, 19, 15, 15, 16, 16, 16, 15, 15, 17, 14, 14, 15, 17, 20, 17, 18, 15, 18, 17, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 447 200 [14, 15, 18, 16, 15, 18, 15, 17, 15, 17, 19, 14, 14, 15, 16, 13, 15, 16, 17, 16, 15, 17, 16, 17, 14, 16, 17, 15, 16, 15, 15, 14, 15, 17, 14, 16, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 447 240 [16, 17, 14, 17, 17, 15, 15, 16, 15, 15, 17, 15, 16, 16, 15, 16, 18, 15, 17, 18, 17, 15, 15, 15, 15, 14, 21, 16, 16, 15, 16, 15, 19, 15, 15, 15, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 447 280 [14, 15, 16, 16, 16, 17, 15, 16, 15, 17, 14, 15, 14, 17, 16, 16, 17, 15, 16, 16, 17, 15, 15, 18, 18, 15, 16, 16, 17, 15, 16, 17, 18, 16, 16, 17, 15, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 447 320 [16, 15, 16, 15, 20, 15, 14, 14, 16, 16, 16, 15, 19, 15, 16, 14, 16, 16, 16, 15, 15, 15, 15, 19, 17, 16, 15, 15, 14, 16, 17, 15, 15, 15, 17, 15, 15, 19, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 447 360 [15, 16, 16, 16, 14, 17, 18, 16, 15, 15, 16, 15, 16, 16, 17, 16, 15, 17, 15, 15, 15, 19, 15, 15, 16, 17, 14, 16, 16, 15, 16, 15, 18, 15, 19, 15, 18, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 447 400 [17, 16, 15, 19, 15, 16, 16, 14, 17, 16, 15, 15, 17, 16, 16, 16, 16, 15, 16, 14, 16, 18, 14, 17, 18, 18, 18, 15, 17, 19, 16, 16, 14, 17, 16, 14, 17, 16, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 448
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 447 440 [15, 18, 18, 17, 14, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 448
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 448 0 [19, 16, 15, 16, 16, 15, 15, 15, 16, 14, 18, 15, 17, 14, 14, 16, 18, 15, 14, 16, 17, 15, 15, 16, 15, 16, 19, 16, 18, 14, 18, 15, 14, 16, 15, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 448 40 [16, 15, 15, 15, 18, 17, 15, 15, 15, 15, 17, 17, 14, 19, 14, 15, 17, 15, 16, 17, 15, 17, 15, 19, 19, 16, 16, 15, 13, 16, 14, 17, 16, 15, 16, 14, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 448 80 [16, 17, 17, 15, 16, 14, 15, 16, 15, 17, 14, 15, 18, 15, 16, 16, 23, 15, 15, 17, 15, 18, 15, 16, 16, 16, 15, 16, 14, 16, 19, 15, 15, 16, 16, 17, 14, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 448 120 [17, 18, 15, 15, 16, 14, 15, 17, 16, 16, 16, 17, 17, 15, 16, 18, 16, 17, 17, 16, 15, 16, 16, 16, 16, 16, 15, 18, 15, 15, 15, 14, 16, 15, 14, 17, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 448 160 [15, 17, 16, 16, 15, 15, 14, 17, 17, 14, 15, 16, 17, 15, 15, 17, 15, 14, 17, 17, 14, 18, 17, 17, 16, 15, 16, 17, 16, 15, 15, 15, 16, 15, 15, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 448 200 [16, 15, 16, 15, 15, 14, 15, 15, 15, 16, 18, 17, 18, 16, 17, 13, 15, 15, 17, 16, 15, 16, 16, 15, 17, 16, 17, 15, 17, 18, 15, 15, 16, 15, 17, 14, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 448 240 [17, 18, 18, 15, 16, 19, 17, 16, 16, 17, 14, 15, 17, 14, 15, 16, 18, 15, 15, 16, 16, 16, 17, 15, 16, 16, 19, 17, 15, 17, 17, 17, 16, 16, 14, 14, 14, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 448 280 [19, 14, 17, 14, 15, 17, 17, 17, 15, 16, 16, 15, 17, 15, 17, 16, 17, 17, 18, 16, 15, 14, 14, 16, 17, 18, 15, 17, 16, 15, 16, 15, 15, 16, 16, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 448 320 [16, 16, 14, 15, 15, 18, 16, 16, 18, 15, 15, 15, 16, 16, 16, 16, 15, 13, 15, 23, 15, 16, 17, 18, 15, 15, 21, 15, 16, 16, 16, 16, 18, 15, 16, 18, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 448 360 [15, 18, 19, 14, 15, 15, 16, 15, 16, 14, 15, 16, 15, 15, 19, 15, 16, 16, 16, 16, 16, 16, 16, 16, 20, 15, 16, 16, 15, 18, 14, 16, 17, 16, 15, 15, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 448 400 [15, 15, 15, 15, 16, 18, 15, 15, 17, 15, 15, 17, 15, 16, 16, 15, 14, 16, 16, 17, 14, 15, 16, 16, 17, 15, 17, 16, 16, 15, 15, 14, 16, 15, 15, 15, 16, 16, 16, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 449
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 448 440 [15, 15, 16, 18, 16, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 449
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 449 0 [15, 16, 14, 15, 15, 16, 17, 18, 15, 15, 15, 17, 15, 16, 16, 17, 15, 15, 14, 18, 18, 15, 14, 19, 16, 19, 17, 15, 15, 16, 15, 17, 16, 15, 17, 15, 16, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 449 40 [18, 20, 16, 15, 20, 16, 15, 14, 16, 16, 17, 14, 14, 15, 15, 17, 16, 17, 16, 16, 18, 16, 15, 14, 15, 16, 15, 17, 16, 14, 15, 18, 17, 15, 15, 14, 15, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 449 80 [16, 15, 14, 15, 18, 15, 14, 15, 15, 15, 18, 15, 16, 15, 16, 19, 17, 15, 15, 16, 19, 16, 15, 16, 15, 16, 16, 15, 14, 15, 18, 15, 15, 15, 15, 16, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 449 120 [16, 15, 14, 17, 15, 15, 17, 16, 16, 16, 16, 16, 17, 15, 15, 16, 14, 16, 17, 17, 17, 15, 16, 15, 17, 16, 18, 16, 17, 15, 17, 17, 17, 16, 19, 16, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 449 160 [16, 14, 16, 16, 16, 14, 17, 17, 15, 14, 17, 15, 17, 14, 14, 14, 15, 16, 15, 16, 14, 17, 15, 16, 15, 14, 17, 16, 14, 17, 17, 15, 15, 17, 15, 15, 16, 13, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 449 200 [14, 14, 15, 16, 15, 16, 16, 16, 17, 18, 17, 15, 16, 15, 16, 15, 18, 17, 16, 15, 14, 17, 14, 17, 15, 16, 13, 16, 17, 15, 16, 16, 15, 19, 21, 14, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 449 240 [16, 15, 18, 16, 15, 18, 14, 15, 16, 14, 15, 15, 15, 14, 14, 16, 19, 16, 15, 16, 16, 15, 14, 17, 18, 16, 14, 17, 15, 15, 16, 17, 17, 15, 16, 16, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 449 280 [16, 16, 17, 19, 15, 16, 17, 15, 16, 17, 17, 16, 15, 16, 18, 14, 15, 14, 15, 15, 14, 16, 14, 15, 17, 17, 20, 16, 16, 17, 16, 14, 16, 14, 15, 15, 17, 15, 19, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 449 320 [15, 17, 16, 14, 17, 19, 22, 18, 15, 15, 16, 17, 18, 17, 16, 18, 16, 16, 18, 15, 18, 15, 19, 17, 19, 16, 16, 17, 15, 15, 15, 16, 15, 16, 18, 16, 14, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 449 360 [15, 16, 14, 16, 15, 14, 16, 16, 13, 15, 16, 14, 14, 16, 15, 16, 14, 16, 15, 17, 15, 16, 18, 15, 16, 16, 18, 15, 17, 15, 15, 16, 17, 17, 16, 15, 18, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 449 400 [16, 20, 15, 16, 18, 15, 16, 15, 15, 15, 16, 15, 17, 16, 16, 16, 15, 14, 17, 15, 20, 16, 16, 15, 13, 14, 17, 16, 17, 15, 14, 15, 16, 17, 15, 16, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 450
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 449 440 [16, 16, 15, 16, 15, 14, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 450
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 450 0 [19, 16, 15, 15, 16, 19, 16, 17, 14, 17, 16, 16, 16, 15, 17, 17, 15, 15, 17, 15, 15, 17, 16, 16, 21, 15, 13, 17, 15, 17, 18, 16, 15, 15, 16, 15, 17, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 450 40 [15, 16, 18, 16, 16, 16, 16, 16, 14, 15, 16, 15, 18, 15, 14, 17, 16, 15, 14, 14, 15, 16, 14, 14, 15, 14, 16, 17, 15, 14, 16, 15, 18, 15, 15, 18, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 450 80 [15, 15, 16, 19, 16, 18, 16, 15, 16, 15, 15, 16, 15, 18, 16, 17, 15, 15, 16, 16, 19, 16, 18, 17, 14, 15, 15, 14, 16, 16, 17, 16, 16, 15, 14, 14, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 450 120 [15, 14, 18, 15, 15, 15, 15, 17, 16, 18, 15, 16, 13, 15, 17, 15, 19, 16, 17, 14, 18, 16, 17, 15, 15, 18, 16, 16, 16, 19, 16, 17, 17, 15, 15, 14, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 450 160 [16, 16, 15, 17, 16, 17, 15, 15, 21, 15, 15, 18, 16, 15, 15, 16, 15, 16, 15, 16, 15, 16, 15, 17, 16, 15, 15, 15, 16, 19, 15, 17, 17, 14, 15, 15, 16, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 450 200 [16, 15, 17, 14, 17, 16, 18, 17, 15, 16, 17, 16, 16, 19, 16, 15, 16, 16, 15, 16, 18, 15, 16, 17, 16, 15, 15, 15, 17, 15, 15, 15, 16, 15, 18, 18, 16, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 450 240 [14, 16, 13, 15, 17, 15, 15, 15, 15, 16, 18, 15, 16, 17, 14, 15, 16, 14, 15, 17, 16, 14, 15, 15, 15, 18, 17, 15, 16, 15, 15, 19, 16, 15, 16, 19, 16, 16, 16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 450 280 [15, 15, 16, 17, 15, 14, 16, 15, 15, 17, 16, 15, 15, 17, 15, 15, 22, 15, 16, 17, 15, 17, 15, 15, 16, 17, 15, 15, 15, 19, 15, 18, 16, 17, 20, 16, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 450 320 [14, 15, 14, 17, 15, 15, 16, 17, 16, 22, 15, 15, 18, 18, 17, 16, 18, 15, 15, 18, 15, 14, 15, 17, 16, 18, 15, 14, 17, 15, 16, 15, 17, 16, 15, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 450 360 [17, 15, 17, 15, 15, 15, 16, 16, 14, 14, 17, 17, 17, 15, 15, 17, 15, 17, 15, 16, 18, 15, 15, 15, 15, 17, 18, 18, 16, 16, 16, 15, 15, 18, 15, 17, 18, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 450 400 [17, 16, 14, 16, 16, 16, 16, 15, 17, 16, 16, 15, 16, 16, 15, 17, 16, 14, 17, 16, 15, 17, 15, 19, 16, 14, 15, 16, 14, 15, 14, 16, 15, 16, 14, 14, 14, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 451
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 450 440 [16, 17, 15, 16, 15, 17, 14, 16, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 451
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 451 0 [15, 16, 15, 15, 14, 15, 15, 16, 15, 17, 16, 15, 16, 16, 14, 14, 15, 15, 15, 14, 16, 14, 16, 15, 18, 15, 18, 15, 15, 16, 16, 15, 16, 15, 16, 15, 15, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 451 40 [15, 15, 15, 15, 16, 15, 14, 19, 14, 17, 16, 16, 15, 19, 18, 18, 15, 15, 15, 15, 17, 17, 16, 19, 15, 14, 18, 17, 16, 17, 15, 15, 17, 16, 16, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 451 80 [15, 17, 16, 16, 17, 18, 16, 15, 15, 15, 16, 17, 14, 15, 15, 13, 15, 16, 14, 15, 16, 15, 15, 16, 16, 15, 17, 15, 16, 14, 16, 17, 14, 15, 17, 16, 17, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 451 120 [17, 18, 15, 15, 15, 16, 14, 17, 16, 15, 15, 15, 18, 17, 16, 15, 15, 16, 17, 16, 15, 15, 16, 14, 14, 16, 14, 15, 16, 14, 15, 15, 15, 14, 15, 15, 16, 16, 15, 22] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 451 160 [16, 14, 17, 16, 16, 15, 17, 15, 15, 15, 15, 17, 16, 18, 15, 15, 16, 17, 17, 16, 18, 15, 16, 17, 17, 17, 15, 13, 16, 15, 16, 15, 15, 15, 18, 20, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 451 200 [16, 16, 15, 17, 17, 15, 15, 24, 14, 15, 14, 16, 15, 15, 15, 18, 16, 14, 16, 15, 15, 15, 15, 15, 17, 14, 17, 15, 16, 14, 16, 15, 15, 15, 17, 15, 15, 14, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 451 240 [16, 17, 14, 16, 15, 15, 15, 16, 13, 17, 16, 18, 17, 16, 16, 18, 15, 19, 15, 16, 16, 16, 17, 14, 15, 15, 15, 17, 16, 22, 15, 15, 16, 16, 15, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 451 280 [15, 15, 15, 15, 15, 15, 15, 20, 16, 16, 21, 13, 15, 15, 16, 15, 14, 17, 14, 18, 16, 13, 17, 16, 17, 17, 16, 19, 17, 15, 17, 17, 15, 17, 14, 17, 19, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 451 320 [16, 15, 16, 15, 14, 15, 15, 14, 20, 13, 15, 14, 14, 18, 16, 15, 14, 17, 14, 16, 15, 15, 18, 17, 15, 15, 19, 18, 17, 16, 18, 20, 15, 16, 17, 18, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 451 360 [17, 16, 14, 16, 17, 15, 15, 16, 17, 15, 14, 16, 15, 16, 15, 16, 17, 16, 16, 15, 16, 18, 17, 14, 17, 17, 16, 16, 15, 17, 15, 15, 16, 14, 16, 16, 15, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 451 400 [15, 16, 15, 15, 20, 19, 19, 15, 18, 15, 15, 19, 15, 15, 14, 16, 17, 17, 14, 17, 15, 16, 17, 14, 16, 15, 16, 15, 16, 16, 15, 14, 17, 17, 14, 18, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 452
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 451 440 [15, 15, 17, 16, 16, 16, 15, 16, 19, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 452
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 452 0 [16, 17, 15, 15, 15, 16, 15, 15, 16, 15, 17, 17, 17, 15, 16, 14, 17, 16, 16, 15, 14, 15, 16, 16, 15, 15, 18, 15, 16, 16, 16, 14, 14, 16, 16, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 452 40 [15, 14, 17, 16, 15, 16, 19, 17, 16, 19, 15, 16, 16, 17, 15, 16, 17, 17, 15, 16, 15, 17, 20, 16, 16, 18, 17, 16, 15, 16, 16, 16, 17, 19, 16, 16, 16, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 452 80 [16, 17, 17, 16, 18, 15, 14, 19, 17, 16, 15, 16, 15, 17, 17, 15, 16, 16, 15, 15, 15, 17, 17, 15, 15, 17, 15, 15, 14, 17, 16, 16, 17, 16, 14, 15, 18, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 452 120 [19, 18, 17, 16, 17, 16, 15, 19, 17, 16, 17, 17, 16, 16, 15, 17, 16, 16, 15, 15, 16, 15, 16, 17, 16, 15, 17, 15, 14, 16, 20, 15, 17, 17, 15, 15, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 452 160 [15, 16, 17, 16, 20, 15, 14, 18, 14, 14, 16, 16, 13, 16, 18, 15, 16, 15, 16, 16, 20, 21, 15, 17, 19, 16, 17, 16, 18, 16, 16, 18, 15, 15, 16, 17, 15, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 452 200 [16, 17, 15, 14, 17, 15, 14, 16, 14, 16, 15, 15, 17, 18, 17, 16, 17, 16, 15, 16, 16, 15, 15, 17, 18, 14, 15, 17, 16, 19, 16, 15, 16, 18, 18, 15, 18, 17, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 452 240 [17, 15, 17, 16, 17, 18, 17, 15, 15, 16, 17, 18, 16, 15, 15, 14, 16, 16, 17, 14, 16, 15, 15, 16, 17, 15, 18, 13, 15, 15, 15, 18, 17, 16, 17, 16, 17, 15, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 452 280 [14, 15, 15, 15, 16, 16, 16, 15, 17, 17, 15, 16, 17, 18, 15, 18, 15, 19, 15, 16, 16, 15, 16, 19, 14, 19, 16, 17, 15, 15, 17, 17, 16, 17, 16, 15, 16, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 452 320 [15, 16, 16, 15, 17, 15, 17, 16, 14, 15, 15, 14, 17, 16, 17, 15, 20, 15, 15, 15, 15, 19, 16, 15, 19, 15, 14, 17, 15, 16, 17, 17, 16, 16, 15, 16, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 452 360 [16, 15, 15, 15, 17, 18, 19, 17, 18, 17, 16, 16, 15, 15, 14, 16, 17, 16, 18, 15, 16, 15, 17, 16, 14, 18, 16, 19, 16, 16, 13, 19, 17, 15, 17, 16, 20, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 452 400 [15, 15, 18, 14, 14, 16, 15, 18, 16, 16, 15, 21, 17, 13, 15, 18, 16, 14, 15, 16, 15, 16, 16, 14, 18, 16, 16, 17, 15, 15, 14, 17, 16, 15, 16, 15, 18, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 453
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 452 440 [15, 16, 15, 16, 17, 16, 13, 20, 16, 14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 453
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 453 0 [16, 17, 17, 16, 15, 19, 17, 16, 15, 17, 22, 17, 16, 16, 14, 15, 15, 15, 15, 16, 15, 17, 16, 18, 16, 16, 14, 19, 19, 15, 14, 15, 16, 15, 17, 14, 16, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 453 40 [15, 16, 16, 14, 18, 16, 14, 16, 15, 17, 17, 16, 16, 15, 15, 16, 18, 19, 16, 18, 16, 16, 16, 17, 15, 17, 15, 16, 14, 15, 16, 16, 16, 15, 15, 17, 19, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 453 80 [16, 20, 18, 17, 15, 16, 14, 16, 15, 15, 15, 15, 15, 18, 17, 17, 14, 17, 16, 16, 17, 16, 14, 15, 17, 16, 16, 14, 16, 15, 17, 17, 18, 14, 15, 16, 16, 17, 20, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 453 120 [16, 15, 15, 16, 15, 18, 19, 17, 17, 15, 15, 15, 18, 16, 15, 16, 16, 15, 16, 16, 16, 17, 14, 18, 15, 17, 18, 14, 15, 17, 15, 15, 15, 17, 19, 16, 18, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 453 160 [14, 15, 16, 15, 15, 14, 16, 17, 16, 15, 15, 15, 16, 18, 15, 15, 15, 16, 15, 17, 15, 15, 16, 15, 14, 16, 15, 16, 15, 20, 15, 15, 19, 16, 17, 15, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 453 200 [16, 16, 17, 15, 16, 17, 16, 15, 14, 13, 17, 16, 18, 18, 16, 15, 16, 17, 13, 16, 18, 14, 14, 16, 15, 17, 16, 16, 15, 16, 16, 17, 15, 16, 17, 16, 14, 18, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 453 240 [16, 15, 14, 16, 17, 15, 15, 15, 17, 16, 18, 15, 15, 15, 16, 18, 15, 16, 15, 15, 15, 18, 16, 16, 15, 15, 15, 17, 17, 15, 14, 15, 17, 15, 16, 20, 16, 16, 15, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 453 280 [16, 16, 15, 14, 15, 16, 15, 16, 18, 15, 17, 15, 15, 16, 16, 17, 15, 16, 16, 16, 14, 16, 15, 15, 16, 15, 15, 16, 17, 17, 14, 18, 17, 14, 17, 15, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 453 320 [16, 15, 16, 15, 17, 17, 16, 15, 14, 17, 13, 15, 16, 16, 16, 15, 15, 18, 17, 15, 14, 16, 16, 16, 17, 17, 15, 17, 15, 15, 15, 15, 16, 15, 16, 15, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 453 360 [16, 15, 18, 14, 19, 15, 14, 15, 16, 15, 15, 16, 19, 15, 16, 17, 16, 15, 16, 17, 19, 14, 16, 15, 15, 16, 16, 15, 15, 14, 17, 15, 13, 15, 16, 15, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 453 400 [17, 15, 14, 15, 14, 15, 16, 17, 15, 15, 17, 15, 17, 16, 15, 16, 16, 17, 15, 15, 15, 16, 14, 18, 14, 16, 16, 16, 15, 15, 13, 19, 15, 16, 17, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 454
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 453 440 [14, 15, 17, 15, 16, 18, 16, 16, 19, 16, 18, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 454
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 454 0 [16, 15, 15, 15, 15, 16, 16, 15, 14, 15, 15, 16, 14, 19, 15, 16, 15, 18, 16, 15, 16, 20, 19, 17, 15, 16, 18, 15, 15, 15, 15, 18, 15, 16, 14, 18, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 454 40 [16, 15, 15, 15, 16, 17, 18, 15, 15, 14, 14, 15, 15, 16, 14, 15, 16, 17, 15, 15, 14, 14, 16, 15, 15, 15, 17, 16, 16, 18, 15, 16, 15, 18, 16, 17, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 454 80 [16, 15, 15, 16, 15, 17, 15, 15, 14, 15, 15, 16, 14, 15, 18, 17, 16, 15, 13, 18, 18, 16, 16, 15, 15, 16, 15, 14, 15, 15, 16, 15, 17, 15, 16, 15, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 454 120 [15, 15, 16, 17, 15, 15, 15, 18, 15, 15, 18, 14, 16, 16, 16, 15, 15, 15, 14, 17, 16, 14, 16, 16, 15, 17, 17, 17, 17, 14, 15, 15, 16, 17, 16, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 454 160 [18, 16, 16, 16, 15, 16, 17, 15, 15, 15, 16, 14, 15, 18, 17, 14, 15, 16, 15, 14, 17, 16, 15, 14, 14, 14, 15, 16, 16, 16, 17, 14, 15, 17, 16, 14, 17, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 454 200 [16, 15, 15, 17, 18, 16, 16, 15, 17, 15, 15, 17, 15, 16, 17, 16, 16, 14, 15, 14, 15, 15, 18, 15, 16, 16, 14, 19, 14, 15, 16, 16, 16, 16, 16, 16, 16, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 454 240 [16, 14, 18, 15, 15, 17, 16, 15, 17, 17, 14, 16, 15, 16, 14, 17, 15, 16, 17, 14, 16, 16, 15, 15, 16, 16, 17, 16, 15, 15, 16, 15, 17, 15, 15, 15, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 454 280 [15, 16, 16, 16, 19, 18, 19, 15, 19, 15, 15, 16, 17, 18, 16, 18, 14, 15, 17, 16, 18, 14, 15, 16, 14, 16, 16, 15, 17, 15, 17, 16, 16, 15, 16, 16, 14, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 454 320 [15, 15, 18, 15, 15, 16, 18, 16, 17, 15, 15, 17, 15, 16, 15, 17, 16, 16, 16, 17, 15, 16, 16, 19, 17, 18, 16, 15, 15, 16, 16, 15, 15, 16, 19, 16, 17, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 454 360 [16, 16, 14, 15, 15, 14, 16, 16, 14, 16, 17, 17, 15, 16, 15, 15, 17, 15, 15, 15, 14, 15, 17, 19, 16, 16, 16, 16, 16, 17, 14, 16, 14, 17, 15, 18, 16, 17, 20, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 454 400 [15, 16, 16, 15, 16, 17, 18, 16, 17, 16, 17, 14, 15, 15, 16, 14, 16, 18, 14, 14, 16, 16, 17, 15, 15, 15, 15, 16, 14, 15, 16, 15, 16, 14, 16, 14, 15, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 455
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 454 440 [15, 15, 15, 15, 15, 17, 14, 15, 17, 16, 19, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 455
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 455 0 [17, 17, 15, 16, 16, 16, 16, 16, 20, 16, 17, 16, 16, 16, 15, 16, 16, 16, 18, 17, 16, 17, 15, 14, 15, 18, 17, 17, 17, 15, 14, 15, 16, 17, 15, 15, 17, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 455 40 [18, 16, 14, 16, 16, 15, 16, 14, 15, 17, 17, 16, 16, 14, 14, 16, 16, 17, 15, 13, 15, 16, 17, 14, 16, 13, 15, 19, 16, 16, 14, 15, 16, 16, 15, 15, 16, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 455 80 [14, 15, 16, 16, 14, 16, 17, 16, 16, 16, 15, 16, 16, 16, 16, 14, 15, 16, 17, 14, 17, 15, 15, 15, 17, 18, 19, 15, 15, 13, 17, 15, 15, 15, 14, 16, 15, 16, 20, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 455 120 [15, 15, 16, 16, 14, 15, 15, 14, 15, 14, 16, 14, 15, 16, 18, 14, 14, 19, 17, 17, 19, 14, 16, 15, 17, 15, 16, 15, 16, 16, 17, 15, 17, 16, 15, 17, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 455 160 [15, 15, 16, 18, 14, 16, 19, 15, 18, 15, 14, 16, 15, 16, 17, 15, 15, 15, 16, 16, 15, 14, 15, 15, 17, 15, 15, 15, 16, 18, 15, 17, 14, 16, 14, 16, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 455 200 [17, 16, 14, 16, 15, 19, 15, 15, 16, 16, 20, 17, 15, 16, 16, 15, 15, 16, 17, 16, 19, 14, 17, 22, 19, 19, 15, 17, 16, 17, 16, 14, 15, 15, 17, 15, 15, 16, 22, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 455 240 [17, 15, 17, 16, 18, 16, 14, 15, 16, 18, 16, 15, 17, 14, 15, 14, 15, 16, 15, 15, 14, 16, 17, 15, 16, 15, 15, 17, 21, 17, 16, 20, 16, 16, 16, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 455 280 [17, 15, 15, 16, 17, 17, 15, 16, 15, 15, 15, 16, 16, 16, 14, 15, 15, 17, 15, 15, 17, 15, 17, 15, 16, 16, 17, 15, 16, 14, 17, 15, 17, 16, 16, 14, 20, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 455 320 [17, 17, 15, 15, 19, 16, 15, 15, 15, 17, 16, 15, 15, 17, 17, 15, 16, 16, 16, 16, 15, 15, 16, 14, 15, 15, 15, 14, 16, 14, 15, 19, 15, 17, 16, 15, 14, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 455 360 [17, 14, 14, 16, 15, 16, 16, 17, 15, 14, 15, 15, 17, 14, 15, 15, 14, 14, 16, 14, 16, 14, 16, 16, 16, 14, 16, 17, 15, 16, 16, 15, 18, 18, 18, 15, 16, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 455 400 [17, 17, 15, 15, 14, 17, 15, 16, 15, 18, 15, 16, 17, 18, 16, 15, 15, 14, 14, 15, 15, 15, 15, 17, 16, 17, 17, 16, 15, 14, 16, 14, 15, 20, 17, 15, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 456
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 455 440 [14, 16, 15, 17, 16, 17, 14, 16, 15, 18, 17, 17, 16, 16, 19, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
