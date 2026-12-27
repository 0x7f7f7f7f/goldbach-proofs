import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL26 : List Nat := [465, 466, 467, 468, 469, 470, 471, 472, 473]

set_option maxHeartbeats 0 in
theorem rowsOK26 : ∀ t ∈ rowsL26, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 465
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 465 0 [15, 14, 19, 19, 15, 16, 17, 14, 15, 17, 15, 16, 17, 17, 16, 14, 15, 16, 15, 14, 14, 17, 17, 15, 19, 14, 14, 18, 18, 16, 17, 16, 18, 14, 16, 13, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 465 40 [16, 14, 16, 16, 15, 14, 15, 16, 16, 16, 18, 15, 17, 14, 16, 15, 17, 16, 14, 14, 15, 18, 15, 13, 18, 15, 14, 15, 14, 15, 17, 16, 17, 17, 15, 17, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 465 80 [18, 15, 21, 17, 16, 16, 13, 14, 15, 15, 15, 16, 16, 19, 16, 18, 18, 16, 18, 16, 18, 18, 16, 17, 17, 17, 15, 17, 16, 14, 15, 15, 15, 16, 13, 17, 17, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 465 120 [14, 17, 15, 16, 15, 15, 16, 16, 16, 17, 15, 16, 16, 15, 16, 14, 16, 14, 15, 16, 16, 14, 16, 16, 16, 16, 16, 17, 15, 17, 14, 16, 18, 15, 15, 14, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 465 160 [17, 17, 17, 18, 18, 17, 15, 17, 15, 16, 14, 15, 16, 16, 15, 16, 16, 17, 15, 15, 17, 14, 16, 16, 15, 15, 14, 17, 15, 16, 15, 15, 15, 14, 14, 17, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 465 200 [14, 15, 15, 17, 16, 16, 15, 19, 16, 14, 17, 16, 16, 16, 17, 16, 15, 17, 16, 14, 15, 15, 18, 16, 17, 16, 14, 15, 15, 15, 17, 15, 15, 14, 15, 18, 18, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 465 240 [17, 15, 14, 16, 17, 17, 15, 16, 16, 15, 16, 15, 16, 16, 17, 14, 18, 16, 15, 14, 15, 15, 15, 17, 17, 15, 17, 17, 18, 16, 17, 15, 15, 17, 19, 17, 18, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 465 280 [13, 16, 15, 18, 16, 16, 16, 15, 15, 16, 17, 15, 24, 16, 16, 16, 17, 16, 14, 16, 15, 15, 15, 14, 14, 16, 15, 15, 14, 16, 17, 16, 16, 17, 15, 16, 15, 18, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 465 320 [14, 16, 15, 15, 17, 15, 16, 16, 15, 16, 14, 15, 17, 15, 16, 15, 16, 15, 17, 15, 16, 15, 17, 15, 17, 17, 16, 21, 15, 15, 15, 16, 15, 15, 16, 15, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 465 360 [15, 18, 15, 15, 15, 15, 16, 15, 14, 14, 16, 15, 21, 14, 15, 16, 14, 15, 15, 14, 16, 15, 14, 15, 18, 15, 15, 15, 16, 17, 16, 14, 17, 16, 14, 15, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 465 400 [16, 15, 15, 16, 16, 16, 17, 18, 16, 15, 16, 15, 17, 15, 17, 18, 18, 15, 15, 15, 14, 17, 15, 16, 14, 14, 15, 17, 18, 15, 14, 15, 14, 16, 16, 15, 16, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 466
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 465 440 [16, 15, 17, 15, 16, 17, 15, 15, 16, 17, 18, 17, 16, 15, 16, 13, 15, 18, 17, 18, 15, 16, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 466
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 466 0 [15, 15, 16, 16, 14, 14, 14, 17, 15, 15, 16, 15, 15, 17, 15, 15, 17, 14, 14, 15, 15, 18, 16, 16, 16, 15, 14, 19, 16, 15, 17, 15, 16, 15, 17, 14, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 466 40 [16, 15, 16, 16, 17, 15, 17, 15, 20, 14, 19, 15, 15, 15, 18, 18, 16, 16, 14, 19, 17, 15, 16, 15, 15, 15, 15, 15, 16, 13, 15, 16, 16, 14, 18, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 466 80 [15, 16, 16, 15, 19, 15, 16, 18, 15, 16, 19, 19, 16, 16, 17, 16, 14, 16, 16, 18, 14, 15, 17, 14, 14, 16, 16, 18, 17, 16, 15, 19, 15, 16, 15, 20, 14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 466 120 [15, 18, 16, 15, 17, 16, 16, 15, 16, 15, 15, 14, 15, 16, 18, 19, 15, 17, 16, 15, 15, 17, 17, 16, 14, 15, 15, 16, 15, 17, 15, 18, 16, 17, 19, 15, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 466 160 [16, 13, 16, 15, 16, 16, 15, 17, 15, 13, 18, 16, 16, 15, 14, 16, 17, 15, 15, 15, 18, 16, 15, 18, 16, 15, 16, 15, 15, 17, 15, 16, 17, 15, 17, 16, 15, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 466 200 [17, 16, 16, 16, 18, 14, 15, 16, 15, 18, 17, 17, 16, 16, 17, 18, 17, 18, 16, 15, 16, 17, 16, 15, 17, 16, 13, 16, 15, 17, 16, 17, 15, 16, 15, 15, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 466 240 [15, 17, 14, 17, 15, 15, 17, 14, 15, 15, 15, 17, 15, 15, 16, 15, 16, 16, 14, 16, 15, 17, 17, 16, 16, 15, 15, 16, 15, 14, 18, 18, 15, 15, 16, 18, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 466 280 [18, 15, 17, 16, 16, 18, 18, 15, 16, 17, 14, 17, 20, 15, 17, 14, 16, 15, 16, 16, 14, 16, 16, 15, 17, 16, 19, 16, 15, 15, 15, 19, 16, 14, 14, 17, 17, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 466 320 [15, 15, 14, 15, 16, 15, 15, 16, 18, 16, 20, 15, 17, 16, 21, 15, 17, 16, 16, 16, 16, 17, 14, 16, 15, 15, 17, 15, 15, 16, 16, 16, 15, 14, 16, 18, 16, 14, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 466 360 [15, 15, 19, 14, 15, 15, 17, 16, 15, 15, 15, 16, 15, 16, 15, 19, 15, 16, 16, 16, 15, 19, 17, 15, 14, 17, 15, 15, 14, 16, 17, 18, 16, 15, 17, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 466 400 [16, 15, 15, 15, 17, 16, 17, 16, 17, 14, 15, 16, 15, 14, 16, 16, 18, 15, 14, 16, 17, 15, 14, 16, 18, 15, 16, 15, 18, 14, 15, 15, 15, 16, 16, 15, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 467
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 466 440 [16, 15, 18, 16, 15, 18, 17, 15, 15, 14, 15, 16, 17, 15, 18, 16, 16, 19, 16, 16, 15, 16, 16, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 467
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 467 0 [17, 15, 15, 16, 14, 16, 15, 15, 17, 17, 16, 21, 16, 15, 14, 15, 15, 15, 26, 16, 15, 15, 15, 17, 15, 15, 16, 21, 18, 16, 16, 17, 16, 16, 15, 16, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 467 40 [15, 15, 16, 16, 17, 16, 14, 14, 16, 16, 15, 18, 15, 15, 16, 16, 15, 16, 15, 16, 15, 20, 14, 16, 15, 17, 16, 16, 14, 15, 15, 15, 15, 16, 15, 17, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 467 80 [17, 16, 14, 14, 15, 15, 16, 16, 16, 16, 14, 15, 17, 14, 15, 17, 17, 18, 18, 16, 16, 16, 15, 15, 16, 15, 16, 15, 16, 14, 18, 14, 17, 18, 15, 14, 14, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 467 120 [18, 18, 19, 16, 16, 14, 17, 14, 15, 14, 17, 18, 18, 15, 17, 16, 14, 19, 16, 17, 16, 15, 14, 15, 17, 16, 15, 15, 18, 18, 16, 16, 16, 16, 16, 18, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 467 160 [16, 15, 17, 16, 15, 16, 16, 19, 17, 14, 15, 16, 15, 15, 16, 14, 16, 16, 15, 17, 14, 16, 17, 17, 17, 17, 16, 16, 15, 15, 17, 17, 18, 16, 15, 17, 14, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 467 200 [17, 16, 16, 15, 14, 15, 14, 15, 18, 17, 18, 15, 15, 15, 16, 15, 16, 16, 16, 15, 17, 16, 17, 16, 16, 15, 16, 17, 17, 15, 15, 15, 17, 14, 16, 17, 15, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 467 240 [16, 16, 15, 16, 16, 15, 16, 15, 20, 16, 15, 15, 18, 17, 15, 14, 15, 15, 14, 18, 20, 15, 16, 15, 16, 16, 19, 16, 16, 17, 17, 17, 17, 15, 17, 15, 15, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 467 280 [18, 16, 14, 15, 16, 14, 19, 16, 15, 17, 16, 14, 16, 18, 15, 16, 16, 19, 14, 16, 16, 16, 14, 16, 15, 16, 17, 17, 16, 16, 17, 16, 16, 15, 14, 18, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 467 320 [15, 17, 16, 15, 15, 15, 16, 16, 15, 15, 15, 18, 15, 15, 14, 16, 16, 14, 14, 16, 17, 15, 17, 17, 15, 15, 16, 17, 16, 14, 16, 15, 15, 18, 17, 16, 17, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 467 360 [14, 17, 16, 14, 16, 16, 16, 14, 15, 15, 17, 15, 15, 13, 19, 15, 18, 16, 16, 15, 15, 16, 15, 15, 16, 18, 16, 16, 16, 15, 15, 16, 16, 15, 16, 14, 18, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 467 400 [16, 17, 18, 16, 17, 18, 15, 16, 15, 15, 15, 18, 15, 17, 16, 15, 15, 16, 17, 15, 19, 16, 17, 16, 14, 15, 16, 16, 18, 15, 14, 16, 15, 15, 15, 16, 14, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 468
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 467 440 [16, 15, 15, 15, 18, 15, 16, 17, 16, 17, 20, 14, 16, 17, 16, 14, 16, 15, 17, 16, 16, 18, 15, 17, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 468
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 468 0 [19, 16, 15, 18, 16, 16, 17, 15, 14, 18, 15, 14, 18, 14, 15, 16, 17, 16, 21, 17, 16, 14, 15, 17, 15, 17, 15, 16, 17, 15, 19, 13, 15, 16, 15, 15, 15, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 468 40 [16, 14, 14, 14, 16, 18, 19, 17, 16, 14, 15, 16, 16, 15, 17, 15, 15, 15, 15, 17, 16, 15, 17, 14, 16, 16, 16, 18, 16, 15, 18, 15, 16, 15, 15, 16, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 468 80 [17, 14, 15, 17, 18, 15, 14, 15, 15, 15, 15, 14, 16, 17, 15, 15, 15, 15, 17, 17, 16, 14, 17, 15, 14, 15, 17, 16, 15, 16, 21, 16, 17, 16, 15, 16, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 468 120 [17, 17, 18, 17, 15, 16, 15, 16, 19, 16, 15, 16, 15, 16, 16, 18, 15, 16, 17, 14, 16, 17, 15, 15, 15, 16, 17, 15, 15, 17, 15, 15, 14, 15, 18, 15, 16, 17, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 468 160 [15, 18, 15, 17, 15, 15, 15, 15, 16, 16, 15, 17, 14, 15, 17, 16, 16, 16, 15, 15, 15, 16, 16, 16, 16, 15, 14, 15, 16, 16, 15, 15, 16, 15, 15, 15, 16, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 468 200 [14, 16, 15, 17, 15, 17, 16, 15, 16, 15, 15, 17, 15, 14, 13, 16, 16, 15, 18, 16, 18, 16, 16, 15, 15, 15, 15, 14, 14, 17, 16, 14, 16, 17, 15, 16, 14, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 468 240 [17, 17, 15, 17, 15, 16, 15, 16, 15, 15, 17, 15, 15, 17, 14, 16, 16, 20, 14, 16, 17, 14, 16, 16, 15, 15, 16, 16, 16, 17, 16, 15, 15, 16, 16, 15, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 468 280 [15, 15, 15, 15, 16, 14, 16, 18, 15, 16, 16, 15, 16, 16, 14, 16, 18, 17, 15, 16, 17, 18, 14, 14, 15, 15, 16, 14, 16, 15, 16, 17, 15, 17, 16, 15, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 468 320 [16, 16, 13, 15, 16, 15, 16, 17, 15, 15, 15, 16, 15, 17, 14, 16, 15, 15, 18, 14, 16, 17, 16, 15, 17, 15, 15, 16, 15, 15, 18, 14, 16, 14, 16, 15, 16, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 468 360 [15, 17, 20, 17, 15, 17, 16, 17, 15, 16, 16, 17, 17, 16, 16, 17, 16, 15, 16, 16, 17, 16, 15, 14, 14, 17, 16, 15, 15, 17, 16, 15, 16, 17, 15, 17, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 468 400 [14, 15, 15, 17, 15, 19, 15, 16, 17, 15, 15, 17, 17, 15, 16, 17, 18, 15, 16, 14, 16, 17, 15, 15, 16, 16, 17, 15, 17, 15, 15, 18, 15, 17, 16, 16, 16, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 469
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 468 440 [16, 15, 16, 14, 15, 16, 17, 14, 15, 16, 20, 16, 16, 15, 16, 17, 15, 16, 13, 14, 16, 15, 16, 15, 17, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 469
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 469 0 [16, 16, 17, 16, 16, 16, 17, 17, 15, 14, 18, 16, 16, 17, 15, 16, 16, 17, 17, 15, 17, 15, 18, 16, 19, 16, 17, 14, 15, 19, 15, 14, 16, 19, 16, 15, 16, 20, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 469 40 [15, 19, 16, 17, 18, 15, 15, 22, 17, 18, 20, 15, 13, 15, 15, 18, 16, 16, 18, 15, 16, 15, 16, 16, 16, 14, 17, 14, 15, 16, 15, 16, 16, 16, 16, 15, 15, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 469 80 [14, 17, 18, 16, 15, 15, 16, 16, 16, 17, 18, 14, 14, 18, 15, 15, 15, 15, 15, 15, 16, 16, 16, 14, 19, 17, 15, 17, 16, 17, 15, 15, 16, 15, 15, 14, 14, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 469 120 [16, 18, 18, 17, 15, 17, 15, 16, 20, 16, 16, 16, 20, 17, 15, 17, 16, 16, 16, 18, 17, 14, 15, 15, 14, 16, 21, 14, 18, 15, 14, 15, 15, 16, 17, 15, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 469 160 [15, 15, 17, 16, 15, 15, 16, 17, 17, 14, 17, 16, 17, 15, 14, 16, 16, 18, 16, 17, 19, 16, 15, 18, 17, 16, 17, 16, 17, 16, 17, 16, 14, 15, 17, 17, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 469 200 [16, 17, 14, 15, 17, 16, 15, 18, 15, 16, 14, 17, 17, 15, 16, 14, 16, 15, 16, 14, 14, 16, 16, 17, 16, 15, 14, 17, 17, 16, 17, 17, 17, 17, 20, 15, 18, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 469 240 [17, 16, 16, 19, 15, 16, 17, 16, 18, 17, 15, 15, 16, 15, 15, 15, 16, 15, 16, 17, 15, 17, 16, 14, 17, 14, 17, 15, 16, 15, 16, 15, 14, 16, 19, 14, 20, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 469 280 [15, 15, 20, 16, 16, 15, 18, 15, 16, 15, 17, 15, 16, 17, 15, 17, 16, 18, 15, 17, 17, 16, 17, 16, 17, 14, 15, 17, 15, 17, 17, 16, 15, 15, 14, 15, 17, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 469 320 [17, 17, 16, 14, 15, 19, 15, 15, 15, 17, 17, 17, 14, 15, 16, 16, 15, 16, 16, 17, 18, 15, 15, 15, 15, 14, 17, 12, 15, 16, 15, 15, 15, 17, 16, 15, 14, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 469 360 [16, 17, 17, 16, 14, 16, 19, 17, 14, 18, 15, 17, 15, 17, 18, 15, 14, 15, 15, 17, 19, 16, 15, 16, 16, 16, 17, 15, 17, 16, 15, 15, 17, 14, 16, 15, 17, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 469 400 [14, 16, 15, 17, 15, 15, 18, 15, 15, 20, 17, 15, 15, 15, 18, 17, 16, 14, 18, 15, 15, 16, 17, 16, 19, 15, 18, 14, 18, 15, 16, 16, 17, 17, 16, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 470
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 469 440 [16, 17, 16, 15, 16, 14, 15, 16, 16, 16, 18, 15, 16, 19, 14, 17, 16, 15, 15, 18, 16, 15, 17, 15, 15, 17, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 470
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 470 0 [18, 15, 15, 17, 15, 15, 17, 16, 15, 14, 18, 15, 14, 15, 14, 18, 15, 16, 17, 16, 14, 16, 14, 15, 16, 17, 15, 15, 16, 15, 18, 16, 15, 15, 15, 14, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 470 40 [17, 16, 14, 17, 16, 16, 16, 17, 15, 17, 14, 14, 15, 14, 14, 16, 16, 16, 17, 15, 17, 17, 17, 16, 17, 14, 15, 15, 15, 14, 15, 15, 14, 17, 18, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 470 80 [16, 14, 17, 14, 15, 15, 16, 17, 15, 15, 18, 15, 15, 15, 16, 15, 16, 15, 15, 15, 17, 15, 15, 15, 16, 15, 16, 19, 16, 16, 14, 16, 17, 14, 15, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 470 120 [17, 16, 16, 16, 15, 16, 15, 18, 16, 17, 15, 14, 21, 16, 16, 15, 16, 16, 16, 14, 19, 14, 15, 14, 14, 16, 22, 15, 13, 15, 16, 16, 16, 19, 16, 18, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 470 160 [17, 14, 16, 15, 17, 15, 16, 16, 15, 17, 16, 19, 15, 19, 15, 17, 15, 16, 16, 15, 14, 17, 18, 17, 15, 15, 15, 15, 16, 17, 15, 16, 17, 18, 14, 15, 17, 18, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 470 200 [16, 17, 16, 15, 16, 16, 14, 15, 17, 14, 14, 17, 15, 18, 17, 18, 18, 15, 17, 15, 17, 15, 14, 15, 14, 15, 15, 18, 16, 18, 16, 15, 15, 18, 17, 14, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 470 240 [14, 15, 18, 15, 16, 15, 17, 18, 15, 16, 16, 15, 15, 15, 15, 15, 17, 19, 17, 16, 15, 17, 18, 14, 15, 16, 14, 18, 15, 15, 18, 15, 16, 18, 14, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 470 280 [15, 16, 16, 15, 17, 17, 14, 17, 17, 16, 17, 17, 16, 17, 15, 15, 14, 16, 15, 16, 16, 15, 16, 16, 15, 16, 15, 15, 15, 17, 19, 17, 15, 16, 14, 17, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 470 320 [16, 15, 15, 16, 17, 15, 15, 15, 14, 19, 15, 14, 15, 18, 15, 16, 15, 16, 15, 15, 14, 17, 15, 16, 15, 16, 15, 15, 16, 14, 17, 16, 16, 17, 16, 15, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 470 360 [15, 14, 15, 16, 16, 14, 18, 16, 15, 15, 16, 15, 16, 15, 17, 17, 17, 15, 17, 16, 16, 17, 16, 15, 16, 15, 17, 18, 16, 15, 15, 16, 15, 14, 16, 17, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 470 400 [15, 14, 16, 18, 18, 14, 15, 15, 14, 15, 16, 15, 20, 15, 15, 15, 14, 15, 18, 16, 14, 14, 16, 14, 15, 16, 15, 16, 15, 15, 15, 18, 18, 17, 14, 16, 16, 16, 20, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 471
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 470 440 [15, 16, 16, 17, 15, 15, 15, 14, 16, 16, 15, 16, 15, 15, 14, 17, 17, 15, 17, 18, 15, 14, 15, 16, 16, 15, 14, 17, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 471
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 471 0 [17, 16, 16, 15, 18, 17, 15, 15, 15, 16, 16, 15, 15, 16, 18, 15, 15, 18, 18, 20, 19, 17, 16, 15, 17, 17, 15, 16, 15, 17, 15, 16, 15, 15, 16, 20, 15, 16, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 471 40 [15, 15, 18, 16, 15, 14, 17, 17, 16, 14, 15, 15, 16, 15, 16, 16, 17, 15, 17, 15, 15, 17, 16, 16, 15, 15, 17, 17, 17, 14, 15, 16, 17, 14, 17, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 471 80 [16, 14, 14, 15, 16, 16, 15, 16, 18, 16, 17, 14, 15, 16, 15, 16, 17, 16, 16, 16, 15, 16, 16, 15, 17, 17, 14, 14, 16, 15, 13, 19, 15, 16, 15, 16, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 471 120 [14, 17, 13, 19, 15, 15, 16, 16, 15, 17, 16, 16, 16, 16, 16, 16, 17, 15, 15, 15, 16, 16, 15, 15, 15, 14, 15, 17, 15, 18, 15, 16, 17, 15, 15, 16, 17, 18, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 471 160 [14, 15, 15, 15, 17, 17, 17, 16, 16, 16, 17, 14, 15, 16, 14, 17, 16, 15, 15, 15, 15, 14, 18, 15, 15, 14, 14, 15, 16, 18, 19, 14, 19, 16, 17, 15, 14, 18, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 204
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 471 200 [17, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h204 : y < 205
    · obtain rfl : y = 204 := by omega
      exact good_of_flags (n := 15) gsOK [(676, 1618, -1, 1)]
        (by decide +kernel) (by decide +kernel)
    by_cases h205 : y < 245
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 471 205 [15, 16, 14, 17, 16, 17, 15, 16, 15, 17, 18, 15, 16, 16, 16, 15, 15, 15, 16, 14, 15, 16, 16, 14, 17, 17, 18, 16, 18, 15, 15, 15, 16, 15, 16, 14, 13, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h245 : y < 285
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 471 245 [14, 16, 14, 16, 16, 18, 15, 15, 18, 16, 15, 17, 16, 15, 15, 14, 16, 19, 16, 16, 15, 17, 14, 17, 17, 17, 18, 18, 16, 14, 16, 16, 19, 19, 17, 17, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h285 : y < 325
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 471 285 [16, 18, 15, 16, 17, 15, 15, 18, 13, 15, 16, 17, 16, 16, 16, 16, 16, 15, 16, 17, 15, 14, 15, 16, 15, 15, 15, 16, 15, 15, 15, 16, 15, 15, 16, 15, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h325 : y < 365
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 471 325 [14, 16, 17, 14, 17, 15, 15, 17, 15, 16, 15, 16, 15, 15, 15, 19, 16, 16, 14, 16, 15, 14, 17, 16, 16, 14, 14, 16, 16, 13, 15, 15, 16, 15, 16, 15, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h365 : y < 405
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 471 365 [17, 14, 17, 17, 14, 17, 17, 14, 16, 16, 17, 14, 14, 16, 15, 16, 16, 15, 16, 18, 16, 14, 15, 17, 17, 16, 17, 17, 17, 16, 16, 14, 16, 15, 16, 15, 17, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h405 : y < 445
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 471 405 [17, 17, 16, 15, 16, 18, 15, 15, 16, 16, 14, 16, 15, 15, 16, 15, 16, 14, 16, 16, 16, 14, 15, 18, 16, 15, 15, 15, 17, 15, 14, 17, 16, 17, 15, 17, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h445 : y < 472
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 471 445 [15, 15, 13, 14, 15, 15, 17, 15, 16, 19, 16, 16, 14, 16, 16, 16, 19, 15, 16, 16, 16, 16, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 472
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 472 0 [16, 15, 16, 15, 17, 15, 15, 15, 16, 15, 15, 18, 14, 15, 15, 17, 18, 16, 16, 15, 16, 15, 16, 15, 14, 16, 16, 15, 16, 16, 18, 16, 17, 17, 17, 15, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 472 40 [16, 16, 14, 15, 17, 17, 15, 14, 17, 16, 18, 15, 15, 15, 16, 18, 16, 15, 16, 17, 14, 14, 15, 15, 16, 15, 18, 18, 14, 15, 14, 19, 18, 15, 15, 16, 15, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 472 80 [15, 17, 15, 18, 17, 15, 20, 19, 15, 18, 16, 15, 16, 16, 18, 16, 17, 18, 17, 15, 17, 17, 16, 15, 16, 15, 16, 16, 15, 16, 16, 18, 15, 16, 15, 17, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 472 120 [17, 14, 14, 15, 19, 14, 16, 14, 17, 16, 16, 17, 16, 15, 16, 14, 15, 17, 17, 16, 17, 15, 15, 15, 16, 15, 14, 17, 15, 14, 17, 15, 18, 17, 17, 17, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 472 160 [16, 17, 15, 17, 14, 16, 16, 17, 15, 16, 19, 16, 19, 15, 15, 16, 17, 17, 17, 16, 15, 15, 15, 14, 15, 15, 13, 22, 17, 16, 15, 17, 14, 15, 14, 15, 14, 16, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 472 200 [16, 16, 15, 15, 18, 15, 17, 16, 15, 16, 16, 16, 16, 15, 15, 16, 17, 14, 17, 15, 18, 15, 19, 16, 15, 15, 16, 15, 17, 15, 15, 14, 17, 15, 15, 15, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 472 240 [15, 15, 17, 15, 14, 16, 17, 16, 16, 16, 16, 16, 16, 15, 16, 15, 15, 16, 16, 15, 15, 15, 17, 18, 16, 16, 16, 15, 15, 19, 19, 15, 16, 15, 15, 17, 17, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 472 280 [16, 17, 15, 16, 17, 19, 15, 17, 15, 15, 16, 16, 15, 14, 15, 19, 15, 21, 15, 14, 16, 15, 17, 16, 16, 14, 17, 16, 16, 15, 17, 17, 15, 16, 17, 17, 17, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 472 320 [15, 16, 16, 17, 16, 16, 18, 16, 15, 15, 18, 17, 16, 15, 17, 16, 16, 15, 17, 16, 15, 16, 16, 16, 17, 16, 18, 17, 17, 14, 16, 15, 15, 16, 16, 17, 17, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 472 360 [14, 17, 16, 15, 14, 16, 17, 15, 18, 15, 16, 14, 16, 16, 19, 16, 16, 15, 13, 14, 15, 15, 16, 15, 17, 14, 16, 16, 16, 16, 15, 15, 17, 14, 15, 17, 16, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 472 400 [15, 17, 17, 16, 15, 16, 16, 15, 17, 17, 15, 17, 15, 16, 15, 15, 16, 16, 17, 15, 15, 14, 15, 16, 15, 20, 17, 16, 14, 15, 15, 15, 14, 17, 14, 16, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 473
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 472 440 [14, 14, 17, 16, 16, 18, 16, 16, 16, 18, 17, 16, 17, 15, 15, 15, 19, 15, 15, 15, 16, 15, 14, 18, 15, 14, 17, 16, 16, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 473
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 473 0 [15, 16, 14, 16, 15, 16, 14, 16, 15, 18, 15, 14, 16, 15, 14, 17, 15, 15, 17, 17, 18, 17, 15, 15, 16, 15, 16, 15, 15, 16, 15, 16, 18, 18, 15, 16, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 473 40 [15, 20, 17, 16, 17, 15, 18, 14, 18, 17, 14, 15, 15, 15, 15, 14, 16, 16, 15, 14, 16, 15, 16, 15, 17, 19, 16, 16, 17, 14, 14, 17, 15, 15, 16, 14, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 473 80 [16, 15, 16, 14, 16, 14, 15, 15, 15, 15, 15, 15, 15, 15, 18, 16, 17, 17, 16, 15, 14, 16, 16, 14, 18, 16, 15, 16, 15, 15, 18, 15, 18, 16, 15, 16, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 473 120 [15, 14, 16, 14, 14, 16, 16, 17, 16, 16, 13, 15, 15, 14, 14, 16, 14, 16, 14, 15, 16, 16, 15, 16, 17, 14, 14, 15, 15, 17, 17, 16, 15, 17, 17, 15, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 473 160 [16, 15, 15, 15, 17, 17, 16, 17, 15, 16, 18, 15, 16, 19, 16, 15, 16, 16, 18, 17, 16, 15, 17, 17, 15, 16, 17, 16, 16, 14, 15, 14, 17, 15, 14, 16, 15, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 473 200 [16, 16, 15, 17, 16, 17, 16, 16, 16, 13, 15, 18, 15, 16, 17, 18, 17, 15, 16, 18, 14, 16, 17, 16, 18, 14, 17, 15, 15, 15, 19, 16, 18, 15, 14, 16, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 473 240 [17, 18, 15, 15, 16, 15, 18, 16, 17, 18, 16, 14, 14, 16, 15, 18, 16, 14, 15, 17, 15, 17, 15, 16, 17, 16, 14, 15, 16, 15, 14, 16, 16, 15, 16, 16, 17, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 473 280 [14, 15, 14, 16, 16, 17, 15, 16, 18, 18, 17, 15, 17, 16, 16, 16, 15, 15, 17, 15, 16, 16, 16, 14, 16, 15, 15, 14, 17, 17, 16, 16, 18, 16, 17, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 473 320 [16, 14, 13, 16, 15, 15, 16, 15, 16, 14, 16, 15, 17, 16, 17, 18, 15, 14, 16, 16, 16, 16, 15, 14, 15, 17, 15, 16, 17, 15, 18, 16, 16, 16, 17, 20, 15, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 473 360 [17, 17, 16, 15, 17, 15, 17, 18, 14, 15, 16, 18, 15, 16, 17, 16, 15, 15, 16, 16, 16, 16, 15, 15, 16, 14, 16, 18, 14, 14, 14, 15, 15, 15, 15, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 473 400 [16, 15, 15, 14, 16, 17, 17, 17, 17, 18, 14, 15, 15, 15, 15, 15, 15, 15, 16, 19, 17, 16, 17, 15, 15, 14, 14, 16, 14, 16, 16, 19, 17, 14, 16, 15, 17, 16, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 474
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 473 440 [17, 15, 17, 15, 15, 16, 14, 16, 16, 16, 14, 16, 15, 15, 15, 15, 15, 18, 14, 16, 17, 16, 16, 15, 16, 16, 16, 15, 15, 15, 17, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
