import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL29 : List Nat := [492, 493, 494, 495, 496, 497, 498, 499, 500]

set_option maxHeartbeats 0 in
theorem rowsOK29 : ∀ t ∈ rowsL29, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 492
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 0 [19, 15, 16, 16, 18, 15, 15, 16, 19, 14, 14, 16, 20, 17, 17, 15, 17, 15, 18, 16, 17, 16, 14, 15, 15, 17, 18, 16, 15, 17, 16, 16, 16, 14, 15, 16, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 40 [15, 15, 16, 16, 15, 15, 17, 15, 16, 18, 16, 16, 15, 19, 15, 15, 17, 18, 17, 18, 17, 16, 17, 17, 16, 16, 17, 16, 15, 18, 16, 15, 17, 15, 16, 18, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 80 [15, 17, 18, 15, 14, 15, 16, 18, 19, 15, 15, 16, 17, 15, 16, 15, 16, 16, 14, 15, 17, 18, 16, 16, 14, 17, 18, 16, 16, 15, 15, 14, 14, 16, 17, 17, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 120 [16, 17, 16, 15, 15, 17, 15, 18, 16, 16, 16, 14, 16, 17, 15, 15, 17, 16, 15, 15, 15, 19, 15, 18, 16, 17, 14, 16, 18, 16, 16, 16, 18, 17, 15, 17, 17, 16, 14, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 160 [16, 17, 19, 15, 17, 16, 16, 16, 15, 18, 15, 16, 14, 15, 15, 16, 15, 16, 16, 16, 14, 16, 14, 17, 15, 16, 15, 16, 17, 15, 15, 16, 14, 14, 16, 15, 15, 19, 19, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 200 [16, 14, 20, 14, 16, 16, 18, 15, 17, 16, 14, 14, 15, 17, 19, 16, 16, 16, 17, 16, 15, 17, 16, 18, 15, 17, 18, 15, 17, 15, 15, 16, 15, 16, 17, 16, 16, 14, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 240 [20, 15, 15, 16, 15, 16, 14, 16, 16, 16, 17, 15, 16, 14, 15, 17, 17, 15, 16, 17, 16, 15, 16, 17, 16, 17, 16, 15, 15, 16, 15, 15, 15, 16, 17, 16, 17, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 280 [16, 15, 16, 16, 16, 17, 16, 15, 15, 16, 16, 17, 16, 17, 16, 15, 17, 17, 15, 16, 15, 15, 15, 16, 16, 14, 16, 17, 16, 17, 16, 16, 15, 15, 15, 14, 19, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 320 [17, 15, 15, 16, 16, 15, 17, 16, 15, 16, 16, 17, 17, 14, 15, 15, 18, 17, 14, 17, 15, 14, 14, 16, 16, 17, 15, 17, 14, 15, 16, 16, 16, 17, 15, 15, 14, 19, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 360 [17, 16, 19, 18, 18, 15, 15, 19, 15, 16, 16, 16, 15, 14, 20, 17, 14, 15, 17, 16, 16, 19, 17, 15, 15, 15, 17, 18, 20, 16, 15, 17, 20, 14, 15, 17, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 400 [15, 15, 14, 14, 16, 16, 15, 15, 16, 16, 14, 15, 18, 16, 16, 15, 16, 14, 16, 17, 15, 17, 15, 15, 15, 16, 16, 15, 16, 16, 14, 18, 19, 16, 16, 16, 15, 14, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 492 440 [15, 17, 20, 16, 16, 15, 15, 17, 16, 14, 15, 13, 15, 16, 16, 17, 16, 17, 18, 17, 14, 14, 16, 16, 17, 16, 15, 16, 14, 15, 18, 15, 14, 15, 17, 16, 15, 18, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 493
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 492 480 [16, 16, 15, 15, 17, 16, 17, 17, 16, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 493
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 0 [16, 14, 14, 15, 15, 15, 15, 16, 16, 16, 14, 15, 16, 14, 18, 17, 16, 16, 14, 16, 15, 17, 14, 14, 16, 17, 15, 15, 18, 15, 15, 16, 18, 17, 17, 16, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 40 [17, 17, 16, 15, 14, 14, 16, 15, 14, 18, 16, 14, 19, 17, 15, 14, 17, 14, 15, 16, 16, 16, 14, 14, 15, 15, 15, 15, 16, 15, 17, 16, 16, 15, 14, 20, 16, 16, 19, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 80 [16, 15, 14, 16, 19, 17, 14, 19, 16, 17, 18, 14, 18, 14, 17, 19, 15, 17, 17, 15, 15, 17, 16, 16, 16, 17, 14, 16, 16, 15, 17, 15, 14, 18, 14, 17, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 120 [15, 17, 14, 14, 17, 17, 15, 15, 18, 18, 15, 20, 14, 15, 16, 13, 15, 16, 14, 16, 14, 17, 17, 15, 15, 15, 18, 17, 16, 16, 15, 16, 16, 16, 15, 16, 16, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 160 [14, 16, 15, 15, 18, 16, 15, 17, 15, 16, 14, 17, 14, 15, 19, 17, 15, 16, 18, 14, 16, 15, 15, 17, 15, 15, 16, 16, 15, 15, 16, 15, 15, 15, 15, 16, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 200 [22, 15, 18, 15, 15, 16, 17, 16, 15, 17, 15, 15, 15, 17, 16, 20, 16, 16, 16, 18, 16, 19, 15, 16, 16, 16, 16, 15, 15, 17, 17, 14, 15, 15, 15, 17, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 240 [14, 18, 16, 15, 14, 15, 14, 16, 18, 14, 14, 16, 15, 16, 14, 15, 16, 14, 15, 16, 15, 19, 15, 15, 16, 16, 16, 16, 16, 15, 14, 16, 16, 15, 15, 18, 17, 15, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 280 [17, 20, 15, 15, 15, 18, 16, 16, 16, 16, 16, 14, 15, 15, 13, 14, 17, 15, 17, 18, 15, 15, 16, 16, 13, 15, 15, 17, 16, 16, 16, 21, 17, 14, 16, 15, 16, 14, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 320 [15, 17, 18, 16, 17, 16, 15, 14, 15, 16, 17, 16, 16, 15, 15, 15, 15, 15, 15, 20, 16, 16, 16, 15, 18, 16, 15, 16, 14, 16, 15, 17, 16, 14, 16, 15, 16, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 360 [18, 17, 16, 16, 15, 14, 15, 15, 14, 15, 18, 14, 18, 15, 18, 16, 14, 14, 16, 14, 14, 16, 17, 15, 17, 16, 15, 15, 17, 19, 17, 15, 19, 16, 16, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 400 [16, 15, 16, 15, 15, 15, 15, 18, 16, 16, 15, 19, 17, 15, 17, 15, 16, 15, 20, 17, 16, 16, 16, 16, 16, 14, 14, 17, 14, 13, 16, 15, 15, 19, 17, 16, 18, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 493 440 [15, 15, 16, 15, 15, 16, 18, 16, 17, 15, 18, 16, 15, 15, 16, 15, 15, 18, 15, 16, 15, 17, 15, 17, 15, 15, 15, 17, 17, 17, 17, 15, 14, 17, 15, 16, 14, 15, 22, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 494
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 493 480 [17, 15, 14, 17, 16, 16, 15, 15, 15, 16, 17, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 494
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 0 [15, 18, 15, 15, 18, 16, 15, 14, 16, 16, 15, 17, 15, 15, 19, 15, 15, 14, 17, 15, 16, 15, 18, 15, 16, 14, 15, 16, 17, 16, 15, 16, 15, 17, 16, 17, 17, 19, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 40 [15, 17, 16, 18, 14, 15, 16, 16, 16, 15, 15, 17, 16, 15, 17, 14, 15, 15, 15, 16, 16, 14, 17, 15, 15, 14, 16, 15, 16, 18, 16, 15, 14, 15, 16, 14, 18, 15, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 80 [15, 18, 16, 15, 15, 15, 17, 18, 18, 14, 17, 16, 16, 17, 16, 15, 16, 19, 15, 17, 16, 15, 16, 15, 16, 19, 17, 15, 15, 17, 17, 14, 17, 15, 17, 15, 14, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 120 [14, 15, 15, 16, 16, 15, 16, 16, 16, 16, 19, 16, 16, 15, 16, 17, 15, 16, 16, 15, 16, 16, 16, 15, 16, 18, 15, 15, 17, 19, 17, 15, 15, 17, 15, 17, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 160 [16, 15, 13, 17, 17, 16, 19, 15, 17, 16, 19, 14, 15, 16, 15, 16, 15, 16, 18, 16, 14, 15, 15, 15, 15, 16, 16, 16, 16, 15, 15, 18, 15, 17, 15, 14, 18, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 200 [14, 17, 15, 17, 15, 15, 16, 16, 15, 16, 16, 17, 16, 15, 16, 14, 18, 14, 17, 16, 16, 16, 19, 14, 16, 18, 16, 16, 16, 14, 15, 16, 15, 15, 17, 15, 17, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 240 [17, 14, 16, 15, 15, 17, 14, 15, 16, 15, 14, 17, 17, 16, 17, 14, 15, 20, 17, 18, 16, 18, 17, 17, 16, 15, 15, 16, 14, 15, 16, 17, 16, 16, 15, 16, 18, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 280 [14, 15, 14, 14, 17, 16, 15, 18, 16, 16, 16, 15, 17, 14, 14, 15, 14, 18, 15, 16, 15, 17, 17, 16, 17, 15, 16, 15, 16, 18, 18, 14, 14, 19, 15, 15, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 320 [15, 18, 16, 17, 16, 19, 15, 16, 17, 17, 16, 16, 16, 19, 16, 16, 16, 17, 17, 15, 19, 16, 16, 16, 15, 13, 16, 16, 17, 16, 18, 16, 15, 14, 14, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 360 [15, 14, 17, 15, 17, 15, 15, 15, 17, 18, 16, 15, 17, 16, 15, 16, 15, 17, 14, 16, 16, 16, 16, 15, 17, 16, 16, 14, 14, 17, 15, 15, 16, 15, 16, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 400 [15, 18, 18, 17, 16, 15, 14, 18, 15, 16, 14, 15, 15, 16, 15, 15, 16, 16, 16, 16, 16, 13, 14, 16, 16, 14, 14, 15, 17, 15, 16, 16, 16, 16, 14, 16, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 494 440 [17, 16, 15, 16, 15, 17, 16, 14, 15, 14, 17, 16, 17, 16, 15, 16, 15, 16, 16, 16, 15, 15, 17, 14, 15, 21, 14, 14, 18, 17, 17, 14, 16, 15, 18, 17, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 495
    · exact chkR_good' (L := 15) gsOK
        (show chkR gs 494 480 [15, 16, 16, 15, 15, 17, 16, 15, 15, 15, 15, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 495
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 0 [15, 15, 18, 16, 14, 14, 15, 16, 15, 16, 14, 15, 17, 16, 16, 15, 15, 16, 18, 15, 15, 15, 16, 15, 16, 14, 15, 15, 14, 14, 16, 18, 15, 15, 16, 14, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 40 [14, 18, 15, 17, 17, 19, 16, 15, 17, 15, 15, 15, 16, 16, 16, 15, 17, 16, 18, 16, 20, 14, 16, 15, 16, 16, 15, 15, 17, 16, 18, 15, 19, 15, 16, 16, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 80 [17, 16, 15, 18, 17, 17, 17, 14, 17, 16, 15, 17, 16, 16, 16, 14, 16, 15, 15, 16, 18, 16, 14, 16, 15, 15, 18, 17, 18, 17, 19, 13, 16, 15, 17, 17, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 120 [17, 16, 16, 17, 17, 16, 14, 16, 16, 18, 15, 15, 16, 16, 18, 16, 18, 17, 15, 16, 14, 17, 16, 15, 18, 14, 16, 16, 15, 15, 16, 16, 20, 15, 15, 17, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 160 [15, 15, 17, 17, 17, 17, 15, 16, 16, 16, 16, 15, 17, 16, 15, 15, 17, 15, 14, 16, 16, 15, 16, 15, 15, 17, 16, 14, 15, 16, 20, 14, 16, 17, 16, 15, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 200 [15, 15, 15, 16, 15, 18, 15, 18, 15, 15, 17, 15, 15, 15, 18, 17, 15, 15, 14, 16, 17, 15, 15, 15, 17, 17, 14, 16, 15, 15, 15, 15, 17, 16, 17, 14, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 240 [16, 17, 17, 15, 17, 16, 15, 17, 17, 17, 15, 15, 16, 17, 13, 15, 14, 19, 17, 16, 18, 14, 17, 18, 18, 14, 16, 16, 16, 16, 15, 18, 15, 15, 15, 16, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 280 [15, 17, 17, 17, 14, 14, 15, 16, 15, 17, 16, 18, 15, 16, 17, 14, 17, 15, 15, 17, 16, 14, 16, 16, 16, 15, 16, 15, 14, 15, 16, 15, 16, 15, 16, 16, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 320 [18, 18, 16, 14, 16, 15, 15, 15, 16, 17, 16, 17, 15, 15, 18, 16, 18, 17, 16, 15, 14, 17, 14, 13, 17, 15, 16, 16, 16, 16, 17, 16, 15, 17, 15, 16, 17, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 360 [13, 17, 15, 15, 18, 17, 15, 18, 16, 16, 15, 17, 15, 16, 17, 16, 15, 15, 15, 17, 14, 17, 17, 17, 15, 16, 16, 13, 18, 15, 15, 16, 16, 16, 14, 17, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 400 [16, 18, 16, 16, 15, 16, 17, 15, 17, 14, 16, 15, 15, 16, 17, 15, 17, 15, 15, 15, 17, 16, 16, 15, 18, 17, 16, 14, 16, 15, 20, 14, 17, 15, 17, 15, 17, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 495 440 [16, 18, 15, 17, 16, 16, 17, 17, 16, 15, 16, 17, 17, 16, 15, 13, 16, 15, 19, 17, 16, 17, 16, 18, 19, 15, 17, 14, 16, 16, 16, 16, 17, 18, 18, 17, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 496
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 495 480 [17, 17, 16, 18, 14, 15, 15, 16, 15, 15, 16, 14, 14, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 496
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 0 [15, 16, 17, 16, 17, 15, 18, 17, 14, 16, 15, 16, 16, 16, 16, 16, 21, 18, 15, 16, 15, 15, 17, 14, 16, 16, 14, 15, 18, 15, 15, 15, 16, 16, 17, 16, 16, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 40 [16, 15, 15, 16, 18, 15, 15, 16, 16, 14, 15, 14, 18, 18, 14, 17, 16, 17, 17, 15, 16, 17, 15, 18, 15, 18, 14, 16, 15, 14, 20, 16, 15, 16, 16, 17, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 80 [17, 15, 15, 15, 14, 17, 15, 16, 14, 14, 15, 17, 15, 15, 19, 15, 14, 17, 17, 14, 16, 15, 15, 17, 17, 15, 15, 18, 16, 18, 15, 17, 17, 18, 14, 15, 16, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 120 [17, 15, 16, 15, 17, 16, 18, 16, 16, 14, 14, 17, 17, 15, 17, 18, 15, 14, 15, 16, 19, 16, 14, 17, 16, 15, 15, 16, 15, 15, 14, 16, 16, 15, 15, 16, 15, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 160 [16, 16, 15, 15, 16, 16, 16, 15, 17, 17, 15, 17, 15, 15, 18, 15, 15, 16, 20, 17, 16, 16, 17, 15, 16, 15, 16, 17, 16, 16, 15, 14, 20, 15, 15, 18, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 200 [16, 14, 16, 14, 15, 15, 15, 16, 17, 18, 15, 16, 16, 14, 16, 15, 15, 16, 15, 17, 14, 15, 16, 17, 14, 19, 18, 15, 17, 15, 14, 15, 17, 18, 17, 16, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 240 [16, 16, 16, 15, 15, 16, 16, 15, 16, 16, 15, 14, 15, 16, 18, 16, 16, 17, 16, 14, 17, 14, 14, 15, 16, 14, 14, 15, 16, 16, 15, 16, 20, 18, 15, 16, 14, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 280 [17, 15, 15, 15, 16, 14, 15, 17, 14, 15, 15, 15, 17, 16, 15, 15, 17, 16, 18, 16, 16, 16, 16, 16, 14, 15, 16, 15, 15, 16, 16, 15, 15, 14, 19, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 320 [14, 16, 16, 15, 16, 15, 15, 15, 15, 17, 16, 16, 15, 16, 17, 17, 15, 14, 18, 15, 15, 16, 15, 14, 15, 16, 17, 16, 14, 16, 15, 14, 17, 16, 16, 20, 16, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 360 [16, 16, 14, 16, 15, 16, 15, 17, 16, 16, 15, 15, 16, 16, 17, 19, 15, 15, 17, 16, 14, 13, 15, 16, 17, 16, 16, 18, 14, 16, 16, 16, 16, 16, 15, 15, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 400 [16, 15, 16, 17, 15, 17, 15, 14, 16, 14, 16, 15, 17, 17, 15, 15, 16, 14, 16, 17, 16, 17, 15, 16, 16, 18, 16, 15, 16, 16, 14, 17, 15, 18, 17, 14, 16, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 496 440 [18, 14, 13, 15, 16, 16, 14, 15, 17, 15, 14, 15, 16, 16, 14, 14, 15, 16, 17, 15, 17, 16, 15, 16, 16, 15, 16, 14, 14, 16, 21, 14, 15, 16, 17, 17, 17, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 497
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 496 480 [14, 15, 17, 14, 20, 15, 16, 17, 17, 15, 18, 16, 16, 16, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 497
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 0 [17, 19, 15, 14, 14, 15, 15, 16, 17, 17, 17, 15, 15, 16, 16, 16, 15, 17, 14, 14, 16, 19, 17, 17, 15, 16, 14, 15, 15, 15, 14, 18, 15, 18, 15, 15, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 40 [15, 15, 19, 15, 16, 14, 15, 16, 16, 14, 16, 15, 18, 17, 16, 15, 16, 15, 16, 16, 20, 18, 15, 18, 16, 14, 18, 14, 15, 17, 18, 15, 16, 14, 15, 15, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 80 [15, 18, 18, 15, 17, 17, 15, 15, 14, 18, 16, 14, 16, 18, 15, 13, 16, 16, 17, 16, 15, 15, 17, 14, 17, 17, 16, 15, 24, 14, 15, 15, 16, 17, 18, 16, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 120 [16, 16, 17, 15, 16, 15, 14, 17, 15, 15, 18, 17, 17, 15, 13, 17, 16, 14, 14, 16, 15, 17, 16, 17, 16, 15, 14, 16, 15, 16, 17, 16, 15, 14, 15, 14, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 160 [15, 16, 14, 15, 14, 14, 17, 16, 16, 15, 17, 15, 15, 16, 17, 16, 18, 17, 16, 14, 15, 16, 15, 16, 17, 18, 14, 16, 17, 14, 15, 16, 15, 18, 15, 17, 17, 19, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 200 [16, 17, 15, 16, 16, 14, 16, 16, 17, 17, 14, 16, 16, 16, 16, 17, 15, 15, 15, 15, 15, 17, 14, 15, 16, 16, 15, 15, 13, 16, 19, 16, 16, 14, 18, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 240 [14, 15, 19, 14, 16, 16, 15, 15, 15, 20, 18, 15, 16, 16, 16, 18, 14, 16, 14, 17, 14, 16, 13, 14, 17, 15, 13, 20, 16, 17, 14, 14, 15, 17, 15, 14, 17, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 280 [16, 17, 16, 13, 14, 17, 14, 15, 21, 14, 14, 15, 17, 15, 16, 18, 17, 17, 16, 14, 17, 16, 15, 16, 14, 18, 15, 17, 14, 17, 17, 17, 15, 16, 15, 16, 19, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 320 [16, 15, 14, 15, 17, 15, 15, 15, 16, 15, 15, 17, 15, 16, 16, 16, 16, 15, 14, 15, 16, 15, 16, 16, 14, 15, 16, 15, 16, 16, 14, 17, 15, 14, 18, 14, 17, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 360 [17, 16, 16, 15, 17, 16, 16, 14, 16, 16, 15, 16, 15, 16, 17, 18, 17, 14, 15, 16, 17, 16, 14, 15, 14, 16, 16, 15, 14, 16, 15, 15, 16, 17, 14, 14, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 400 [14, 15, 15, 16, 21, 18, 16, 17, 17, 16, 15, 15, 15, 14, 15, 15, 16, 16, 16, 17, 16, 16, 16, 19, 15, 16, 17, 15, 14, 16, 17, 14, 17, 14, 16, 16, 16, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 497 440 [16, 16, 15, 17, 20, 17, 15, 17, 15, 14, 15, 15, 16, 15, 16, 16, 16, 16, 18, 16, 15, 14, 15, 16, 17, 16, 16, 17, 16, 16, 15, 14, 14, 18, 17, 16, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 498
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 497 480 [15, 20, 14, 15, 14, 14, 16, 15, 17, 15, 18, 16, 14, 17, 15, 17, 16, 22] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 498
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 0 [19, 17, 17, 17, 16, 14, 18, 15, 14, 15, 16, 16, 18, 17, 16, 17, 15, 15, 18, 15, 16, 16, 15, 15, 16, 17, 15, 16, 15, 18, 15, 17, 16, 15, 18, 18, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 40 [20, 16, 15, 16, 15, 15, 16, 15, 15, 15, 16, 19, 16, 16, 16, 16, 14, 14, 17, 15, 17, 14, 17, 15, 15, 14, 14, 15, 16, 15, 18, 15, 16, 15, 17, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 80 [16, 15, 16, 15, 15, 15, 15, 15, 15, 15, 15, 16, 17, 16, 16, 17, 15, 15, 17, 15, 14, 16, 17, 20, 15, 15, 15, 15, 16, 16, 16, 15, 15, 16, 15, 15, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 120 [16, 16, 14, 18, 15, 18, 16, 15, 15, 14, 14, 17, 15, 15, 19, 17, 15, 17, 14, 19, 16, 16, 19, 15, 15, 20, 17, 16, 17, 16, 15, 14, 19, 15, 15, 15, 17, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 160 [15, 14, 15, 19, 16, 16, 16, 17, 16, 14, 19, 15, 18, 16, 17, 15, 15, 15, 15, 14, 18, 19, 16, 15, 17, 15, 17, 16, 14, 16, 15, 17, 17, 19, 16, 15, 18, 14, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 200 [17, 15, 20, 16, 16, 15, 18, 15, 17, 15, 15, 17, 15, 15, 19, 14, 16, 16, 16, 16, 16, 15, 15, 16, 14, 15, 18, 15, 15, 16, 16, 15, 17, 16, 15, 16, 17, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 240 [15, 16, 16, 14, 15, 16, 16, 16, 14, 15, 16, 15, 15, 15, 14, 17, 16, 16, 15, 15, 15, 15, 18, 16, 15, 17, 15, 14, 14, 16, 15, 15, 15, 14, 15, 16, 15, 14, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 280 [15, 18, 14, 16, 17, 16, 15, 17, 15, 15, 15, 14, 18, 16, 16, 16, 16, 15, 14, 15, 15, 17, 18, 15, 18, 15, 16, 18, 18, 16, 14, 17, 16, 14, 16, 17, 15, 18, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 320 [15, 17, 15, 15, 18, 17, 15, 15, 19, 16, 15, 15, 15, 16, 18, 14, 17, 16, 15, 15, 17, 16, 18, 19, 15, 16, 17, 16, 16, 14, 15, 17, 15, 15, 21, 15, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 360 [17, 17, 15, 16, 15, 15, 17, 15, 16, 16, 15, 14, 17, 15, 16, 16, 16, 15, 15, 16, 15, 15, 14, 16, 16, 15, 15, 15, 15, 17, 16, 15, 17, 17, 16, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 400 [16, 17, 15, 19, 14, 16, 16, 17, 15, 14, 16, 15, 15, 16, 18, 15, 14, 15, 16, 14, 14, 15, 16, 15, 15, 21, 16, 15, 17, 15, 16, 15, 17, 16, 14, 18, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 498 440 [17, 16, 15, 16, 16, 16, 15, 20, 18, 14, 15, 17, 15, 16, 16, 14, 15, 15, 14, 17, 16, 18, 19, 18, 15, 14, 14, 15, 18, 16, 17, 15, 17, 17, 17, 16, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 499
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 498 480 [16, 15, 17, 15, 14, 16, 16, 14, 17, 17, 17, 15, 17, 15, 15, 14, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 499
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 0 [19, 19, 15, 15, 16, 15, 15, 16, 15, 16, 16, 14, 15, 15, 16, 14, 16, 17, 14, 15, 17, 15, 17, 15, 16, 15, 15, 15, 20, 16, 16, 18, 17, 15, 14, 15, 14, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 40 [15, 15, 16, 15, 14, 16, 16, 16, 15, 17, 14, 16, 14, 14, 14, 15, 14, 15, 16, 16, 16, 15, 16, 16, 16, 15, 14, 15, 14, 16, 15, 16, 17, 16, 16, 18, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 80 [16, 14, 14, 20, 16, 16, 14, 16, 16, 17, 15, 15, 17, 16, 15, 15, 16, 13, 16, 15, 19, 18, 16, 16, 15, 16, 15, 17, 17, 16, 17, 15, 18, 16, 16, 16, 18, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 120 [16, 15, 15, 19, 18, 15, 15, 15, 15, 14, 15, 14, 15, 14, 16, 15, 16, 18, 16, 15, 15, 16, 17, 15, 18, 15, 16, 14, 15, 15, 16, 16, 16, 16, 16, 17, 16, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 160 [15, 19, 15, 15, 15, 14, 17, 14, 15, 17, 15, 15, 15, 18, 15, 15, 14, 16, 16, 17, 16, 17, 15, 14, 16, 17, 15, 19, 14, 15, 15, 14, 15, 15, 15, 16, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 200 [14, 15, 17, 14, 15, 16, 15, 17, 17, 17, 15, 15, 17, 15, 16, 16, 17, 16, 17, 15, 17, 16, 18, 14, 16, 17, 14, 16, 15, 17, 16, 14, 17, 16, 18, 17, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 240 [16, 15, 15, 16, 15, 16, 16, 15, 15, 15, 15, 16, 18, 17, 18, 16, 15, 16, 17, 14, 16, 16, 14, 14, 17, 20, 15, 17, 16, 14, 16, 16, 16, 17, 17, 16, 17, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 280 [17, 17, 16, 18, 15, 19, 17, 17, 21, 19, 15, 16, 15, 15, 15, 16, 15, 16, 16, 16, 16, 16, 15, 15, 17, 14, 16, 15, 16, 14, 15, 14, 14, 16, 15, 15, 18, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 320 [16, 15, 15, 15, 16, 16, 14, 15, 15, 16, 15, 15, 16, 20, 17, 17, 16, 17, 17, 16, 16, 15, 15, 19, 17, 19, 17, 16, 15, 16, 19, 16, 19, 15, 17, 15, 16, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 360 [15, 14, 15, 17, 17, 15, 16, 16, 15, 15, 15, 16, 16, 14, 15, 16, 18, 14, 16, 20, 17, 17, 17, 15, 17, 15, 16, 14, 18, 14, 18, 15, 15, 15, 15, 16, 16, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 400 [17, 16, 16, 16, 15, 16, 15, 15, 15, 16, 15, 17, 16, 16, 17, 16, 15, 16, 16, 16, 16, 14, 15, 16, 15, 15, 16, 17, 16, 19, 14, 18, 18, 14, 18, 15, 14, 22, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 499 440 [16, 16, 16, 15, 15, 15, 17, 19, 16, 18, 16, 19, 15, 16, 16, 15, 16, 16, 17, 17, 17, 14, 15, 15, 17, 15, 18, 15, 15, 15, 14, 15, 18, 17, 16, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 500
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 499 480 [18, 16, 14, 15, 16, 14, 14, 15, 15, 15, 16, 14, 16, 16, 14, 15, 16, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 500
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 0 [23, 15, 15, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 16, 15, 16, 17, 15, 16, 16, 15, 16, 15, 17, 17, 16, 17, 17, 19, 15, 17, 15, 15, 17, 14, 15, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 40 [16, 15, 16, 17, 16, 15, 15, 16, 18, 16, 16, 16, 16, 16, 15, 16, 17, 15, 17, 15, 16, 16, 17, 16, 16, 16, 17, 13, 16, 15, 16, 15, 15, 16, 15, 14, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 80 [16, 16, 18, 16, 16, 15, 17, 16, 14, 17, 15, 16, 16, 16, 17, 17, 16, 17, 14, 16, 23, 15, 16, 17, 17, 15, 15, 18, 16, 16, 15, 14, 16, 14, 15, 16, 15, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 120 [17, 16, 15, 16, 15, 14, 15, 15, 13, 14, 15, 18, 16, 15, 15, 16, 17, 17, 15, 14, 17, 15, 15, 16, 15, 15, 15, 18, 16, 14, 16, 14, 17, 14, 15, 17, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 160 [15, 15, 15, 16, 16, 18, 13, 15, 14, 13, 17, 16, 16, 17, 17, 15, 14, 16, 15, 16, 16, 19, 16, 14, 15, 14, 16, 15, 18, 16, 16, 15, 16, 18, 18, 16, 16, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 200 [15, 17, 16, 15, 17, 16, 16, 16, 16, 15, 16, 16, 14, 16, 14, 16, 16, 17, 16, 20, 17, 17, 15, 15, 16, 15, 15, 15, 15, 16, 15, 16, 15, 17, 17, 14, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 240 [15, 16, 15, 16, 13, 16, 17, 15, 17, 14, 16, 16, 16, 15, 14, 16, 16, 16, 15, 16, 14, 15, 16, 16, 17, 17, 16, 16, 15, 16, 16, 15, 15, 15, 15, 19, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 280 [16, 15, 16, 16, 15, 15, 20, 16, 17, 16, 15, 15, 22, 14, 15, 16, 14, 17, 16, 14, 16, 16, 14, 14, 16, 17, 16, 18, 17, 18, 16, 13, 14, 17, 15, 15, 16, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 320 [17, 17, 15, 14, 17, 17, 17, 16, 15, 20, 14, 15, 15, 17, 16, 18, 16, 16, 15, 15, 16, 16, 15, 17, 17, 17, 15, 17, 18, 14, 15, 14, 15, 15, 15, 16, 18, 17, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 360 [14, 17, 15, 15, 15, 14, 16, 16, 16, 15, 17, 20, 13, 16, 15, 14, 14, 17, 16, 15, 15, 16, 18, 15, 18, 18, 16, 15, 16, 17, 15, 14, 15, 14, 16, 14, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 400 [17, 15, 17, 15, 18, 16, 15, 15, 16, 17, 16, 14, 15, 15, 17, 15, 15, 16, 15, 15, 16, 16, 16, 17, 16, 14, 17, 15, 15, 14, 15, 15, 16, 15, 16, 19, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 500 440 [16, 15, 14, 16, 13, 16, 17, 15, 16, 17, 17, 16, 17, 15, 15, 18, 18, 16, 15, 17, 16, 15, 14, 17, 15, 16, 16, 15, 15, 20, 19, 15, 15, 16, 17, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 501
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 500 480 [16, 17, 16, 16, 15, 15, 17, 16, 14, 16, 14, 15, 18, 20, 15, 15, 16, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
