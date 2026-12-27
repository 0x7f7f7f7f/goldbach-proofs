import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL28 : List Nat := [483, 484, 485, 486, 487, 488, 489, 490, 491]

set_option maxHeartbeats 0 in
theorem rowsOK28 : ∀ t ∈ rowsL28, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 483
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 0 [15, 13, 19, 17, 14, 14, 15, 16, 17, 16, 14, 17, 16, 17, 17, 20, 15, 16, 17, 17, 16, 18, 16, 15, 15, 19, 15, 17, 17, 16, 16, 17, 16, 15, 16, 16, 17, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 40 [20, 17, 17, 15, 18, 14, 16, 15, 14, 14, 16, 15, 17, 15, 16, 17, 16, 15, 16, 16, 16, 14, 15, 16, 16, 16, 15, 15, 15, 16, 18, 17, 14, 16, 16, 16, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 80 [16, 16, 15, 16, 16, 15, 15, 16, 16, 18, 15, 17, 16, 16, 16, 16, 14, 19, 16, 15, 15, 18, 15, 15, 14, 15, 15, 17, 16, 15, 14, 15, 15, 17, 16, 16, 16, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 120 [20, 14, 15, 15, 14, 16, 16, 14, 17, 14, 15, 17, 16, 15, 17, 15, 17, 15, 16, 15, 17, 17, 16, 16, 16, 16, 15, 14, 16, 18, 16, 14, 15, 15, 15, 16, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 160 [15, 15, 15, 14, 16, 14, 17, 15, 15, 15, 15, 16, 15, 14, 15, 15, 16, 17, 17, 14, 16, 14, 16, 18, 15, 15, 20, 14, 15, 15, 18, 17, 17, 15, 15, 14, 14, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 200 [14, 15, 16, 16, 16, 15, 15, 16, 15, 15, 16, 15, 18, 17, 16, 15, 15, 15, 16, 18, 17, 17, 16, 15, 16, 17, 15, 17, 15, 16, 15, 14, 16, 14, 15, 18, 16, 18, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 240 [16, 15, 15, 16, 14, 14, 15, 15, 17, 17, 17, 18, 15, 17, 14, 17, 16, 15, 16, 15, 18, 18, 14, 17, 16, 19, 15, 15, 18, 16, 17, 15, 15, 15, 15, 17, 17, 14, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 280 [17, 17, 15, 15, 16, 16, 18, 14, 16, 15, 19, 16, 15, 15, 14, 17, 18, 16, 16, 16, 14, 15, 15, 16, 14, 16, 14, 16, 16, 16, 15, 15, 15, 16, 17, 14, 14, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 320 [17, 15, 18, 18, 17, 16, 16, 15, 15, 17, 16, 16, 17, 15, 15, 15, 16, 17, 15, 16, 16, 15, 15, 17, 17, 16, 14, 18, 15, 16, 15, 18, 16, 14, 15, 14, 16, 16, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 360 [18, 18, 16, 17, 14, 14, 16, 17, 18, 17, 15, 15, 15, 17, 16, 16, 14, 16, 17, 16, 15, 16, 14, 16, 15, 17, 15, 18, 15, 19, 15, 15, 14, 17, 16, 15, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 400 [16, 15, 15, 18, 14, 14, 16, 15, 17, 16, 15, 15, 16, 16, 14, 15, 14, 16, 18, 17, 14, 15, 15, 15, 16, 16, 15, 15, 13, 16, 20, 19, 15, 15, 15, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 483 440 [18, 16, 18, 15, 17, 15, 18, 15, 16, 15, 15, 20, 15, 16, 18, 15, 15, 14, 16, 15, 16, 16, 16, 17, 15, 15, 16, 15, 14, 18, 16, 16, 16, 18, 15, 15, 18, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 484
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 483 480 [17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 484
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 0 [19, 15, 16, 17, 16, 18, 19, 15, 18, 15, 17, 17, 15, 16, 15, 18, 15, 15, 16, 16, 18, 15, 15, 15, 16, 16, 17, 15, 16, 15, 17, 17, 16, 14, 15, 17, 15, 13, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 40 [15, 16, 16, 15, 15, 15, 15, 17, 16, 15, 14, 16, 13, 18, 15, 19, 14, 18, 16, 16, 16, 16, 15, 15, 16, 18, 15, 17, 15, 17, 15, 14, 15, 15, 15, 18, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 80 [16, 15, 18, 16, 17, 16, 14, 17, 16, 15, 16, 16, 17, 15, 17, 17, 17, 15, 15, 18, 16, 15, 16, 15, 14, 15, 15, 16, 17, 15, 15, 18, 16, 16, 15, 15, 16, 13, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 120 [16, 14, 14, 17, 18, 15, 17, 16, 16, 14, 17, 17, 14, 15, 15, 15, 16, 19, 14, 14, 17, 18, 15, 15, 15, 15, 15, 16, 17, 14, 14, 14, 17, 15, 17, 14, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 160 [16, 17, 18, 16, 18, 16, 16, 15, 16, 17, 18, 17, 18, 15, 14, 17, 15, 15, 15, 18, 18, 16, 15, 15, 15, 15, 15, 16, 18, 18, 16, 17, 15, 14, 15, 16, 17, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 200 [16, 16, 18, 15, 16, 15, 17, 15, 15, 17, 16, 15, 20, 15, 15, 15, 14, 15, 17, 16, 15, 17, 14, 14, 15, 16, 14, 16, 16, 15, 17, 16, 15, 16, 16, 18, 19, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 240 [18, 18, 17, 15, 15, 15, 19, 15, 15, 17, 17, 19, 17, 14, 14, 18, 15, 15, 16, 15, 15, 16, 15, 16, 17, 17, 15, 18, 13, 17, 15, 15, 15, 15, 16, 16, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 280 [16, 15, 15, 16, 16, 15, 17, 17, 14, 16, 14, 15, 16, 14, 15, 15, 20, 15, 16, 15, 15, 20, 15, 17, 16, 14, 14, 16, 15, 18, 16, 19, 17, 16, 14, 16, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 320 [16, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 14, 15, 16, 18, 17, 16, 14, 16, 15, 15, 15, 15, 14, 15, 16, 14, 15, 16, 15, 16, 17, 15, 16, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 360 [16, 16, 15, 16, 18, 15, 16, 16, 16, 18, 17, 16, 15, 18, 18, 15, 17, 15, 15, 17, 16, 18, 15, 17, 14, 15, 14, 16, 17, 15, 15, 16, 15, 15, 14, 15, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 400 [16, 17, 16, 16, 17, 16, 15, 20, 14, 17, 17, 17, 21, 16, 16, 16, 15, 13, 15, 18, 15, 17, 15, 16, 15, 17, 16, 14, 15, 17, 14, 16, 16, 16, 14, 17, 14, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 484 440 [15, 17, 16, 17, 14, 15, 18, 15, 18, 17, 16, 15, 15, 17, 16, 15, 15, 16, 17, 20, 16, 15, 18, 15, 15, 17, 14, 17, 16, 16, 16, 15, 17, 17, 16, 14, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 485
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 484 480 [18, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 485
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 0 [15, 16, 19, 16, 17, 15, 15, 16, 16, 17, 16, 15, 17, 15, 17, 17, 15, 16, 17, 16, 16, 15, 16, 14, 16, 14, 14, 15, 15, 14, 17, 16, 14, 17, 15, 19, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 40 [16, 15, 18, 19, 14, 15, 15, 16, 16, 14, 14, 15, 15, 16, 16, 15, 18, 15, 16, 17, 15, 16, 15, 16, 15, 16, 17, 16, 16, 16, 14, 17, 16, 15, 15, 17, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 80 [17, 14, 15, 15, 16, 17, 16, 15, 19, 17, 15, 17, 22, 15, 14, 15, 17, 15, 17, 15, 17, 15, 15, 15, 17, 14, 16, 17, 15, 15, 16, 16, 16, 16, 17, 16, 14, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 120 [16, 16, 20, 15, 15, 17, 14, 16, 15, 16, 16, 14, 17, 14, 15, 16, 16, 17, 15, 14, 15, 16, 16, 15, 16, 16, 15, 15, 16, 15, 15, 16, 16, 16, 17, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 160 [16, 15, 14, 16, 16, 16, 14, 16, 16, 15, 16, 14, 16, 16, 14, 16, 16, 16, 17, 18, 17, 16, 14, 16, 18, 15, 16, 15, 17, 15, 15, 16, 18, 17, 15, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 200 [14, 15, 15, 16, 15, 15, 16, 17, 16, 15, 16, 15, 15, 16, 16, 16, 17, 14, 15, 18, 17, 15, 17, 16, 16, 19, 16, 15, 17, 18, 20, 16, 14, 17, 16, 16, 17, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 240 [18, 17, 15, 17, 16, 15, 17, 16, 14, 18, 15, 15, 16, 14, 16, 17, 15, 17, 14, 16, 14, 14, 17, 15, 16, 15, 14, 15, 17, 15, 16, 14, 17, 15, 17, 15, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 280 [16, 17, 15, 15, 16, 17, 16, 17, 15, 15, 17, 16, 17, 17, 15, 16, 14, 16, 15, 17, 14, 15, 17, 15, 16, 17, 19, 16, 17, 14, 15, 14, 15, 15, 15, 15, 16, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 320 [16, 16, 15, 17, 16, 15, 15, 15, 18, 14, 14, 15, 15, 17, 14, 18, 15, 15, 16, 16, 15, 16, 16, 14, 17, 15, 17, 16, 17, 14, 15, 16, 18, 14, 14, 17, 16, 14, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 360 [18, 17, 14, 17, 19, 17, 17, 16, 15, 16, 16, 15, 13, 15, 18, 16, 15, 17, 16, 16, 18, 16, 15, 15, 16, 17, 17, 17, 16, 17, 16, 18, 14, 15, 15, 14, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 400 [14, 14, 16, 15, 14, 13, 14, 16, 16, 16, 15, 13, 15, 16, 17, 14, 16, 16, 16, 17, 16, 16, 18, 15, 15, 16, 16, 15, 16, 18, 16, 17, 16, 16, 16, 16, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 485 440 [16, 17, 18, 16, 14, 14, 14, 15, 15, 15, 16, 16, 15, 16, 15, 15, 15, 16, 16, 16, 15, 16, 15, 16, 15, 14, 18, 14, 20, 17, 15, 13, 18, 18, 15, 16, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 486
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 485 480 [16, 16, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 486
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 486 0 [15, 16, 17, 15, 15, 14, 15, 16, 17, 17, 17, 16, 15, 17, 16, 16, 15, 15, 18, 15, 14, 17, 16, 15, 15, 17, 17, 14, 14, 16, 15, 16, 15, 15, 14, 15, 17, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 486 40 [15, 16, 15, 15, 17, 14, 15, 19, 17, 15, 17, 15, 16, 19, 18, 15, 16, 15, 18, 16, 16, 15, 17, 15, 15, 15, 15, 14, 17, 19, 18, 16, 15, 15, 17, 16, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 486 80 [15, 18, 17, 17, 15, 16, 15, 18, 14, 14, 14, 16, 15, 15, 15, 15, 16, 18, 15, 15, 16, 17, 15, 18, 16, 15, 16, 16, 16, 16, 14, 18, 17, 20, 15, 17, 16, 15, 20, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 486 120 [16, 15, 16, 16, 15, 18, 16, 15, 14, 18, 16, 21, 17, 16, 17, 15, 16, 17, 17, 15, 16, 16, 15, 15, 16, 14, 15, 15, 16, 15, 18, 14, 14, 15, 14, 17, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 194
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 486 160 [14, 15, 16, 15, 15, 15, 15, 17, 19, 16, 15, 16, 15, 16, 16, 21, 16, 16, 18, 17, 17, 15, 18, 14, 17, 15, 14, 17, 15, 14, 16, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h194 : y < 195
    · obtain rfl : y = 194 := by omega
      exact good_of_flags (n := 14) gsOK [(379, 963, -2, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h195 : y < 235
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 486 195 [17, 15, 14, 14, 14, 16, 15, 16, 15, 16, 15, 18, 16, 18, 17, 16, 15, 14, 15, 16, 14, 18, 16, 15, 18, 18, 14, 15, 15, 15, 16, 16, 17, 15, 15, 17, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h235 : y < 275
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 486 235 [16, 16, 17, 15, 16, 15, 16, 15, 16, 18, 16, 16, 16, 16, 14, 15, 17, 17, 17, 15, 16, 14, 17, 15, 15, 16, 16, 15, 16, 15, 17, 16, 15, 16, 17, 14, 14, 19, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h275 : y < 315
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 486 275 [15, 15, 14, 16, 19, 16, 15, 16, 17, 15, 15, 17, 16, 14, 17, 15, 16, 19, 15, 16, 15, 16, 17, 16, 15, 14, 16, 17, 13, 16, 16, 16, 14, 16, 15, 15, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h315 : y < 355
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 486 315 [16, 15, 15, 15, 15, 18, 15, 16, 14, 19, 17, 16, 19, 15, 16, 16, 16, 15, 14, 15, 15, 15, 16, 15, 15, 15, 15, 17, 14, 15, 17, 17, 18, 19, 15, 17, 14, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h355 : y < 395
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 486 355 [15, 15, 15, 15, 18, 19, 17, 16, 15, 15, 16, 15, 17, 15, 17, 19, 14, 16, 17, 17, 16, 16, 17, 15, 16, 16, 15, 16, 17, 16, 15, 15, 15, 17, 14, 15, 16, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h395 : y < 435
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 486 395 [15, 16, 16, 14, 15, 17, 16, 16, 18, 14, 16, 15, 15, 15, 16, 14, 16, 17, 17, 21, 14, 16, 16, 17, 17, 15, 15, 16, 18, 16, 16, 18, 15, 17, 17, 16, 15, 14, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h435 : y < 475
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 486 435 [20, 16, 16, 17, 15, 15, 16, 14, 17, 16, 15, 15, 17, 16, 17, 17, 18, 17, 17, 16, 14, 14, 15, 16, 14, 14, 14, 16, 16, 16, 16, 19, 15, 14, 15, 16, 14, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h475 : y < 487
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 486 475 [16, 20, 17, 16, 16, 15, 17, 17, 14, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 487
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 0 [16, 15, 18, 15, 18, 15, 14, 16, 16, 15, 14, 15, 16, 15, 18, 18, 16, 15, 16, 15, 16, 15, 17, 17, 15, 16, 16, 15, 15, 15, 21, 15, 16, 14, 16, 16, 17, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 40 [16, 16, 16, 15, 16, 15, 14, 17, 16, 15, 17, 16, 15, 14, 16, 17, 15, 15, 15, 17, 15, 15, 14, 16, 15, 15, 16, 17, 15, 15, 16, 17, 15, 14, 14, 16, 14, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 80 [15, 17, 14, 17, 14, 16, 18, 16, 15, 15, 17, 14, 16, 18, 15, 15, 15, 17, 15, 15, 18, 16, 20, 15, 15, 18, 14, 15, 17, 16, 18, 15, 20, 13, 16, 17, 14, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 120 [16, 15, 15, 15, 15, 16, 17, 15, 16, 19, 14, 15, 16, 18, 18, 18, 18, 17, 15, 17, 14, 17, 15, 14, 17, 15, 15, 16, 17, 16, 16, 15, 15, 15, 15, 15, 16, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 160 [14, 16, 17, 17, 18, 15, 18, 15, 15, 15, 17, 17, 15, 15, 15, 16, 16, 14, 15, 16, 16, 16, 15, 15, 14, 16, 17, 15, 14, 18, 16, 18, 16, 16, 18, 16, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 200 [14, 16, 18, 17, 15, 17, 15, 17, 17, 16, 15, 15, 18, 14, 17, 16, 15, 16, 17, 15, 15, 17, 16, 17, 17, 18, 14, 16, 18, 14, 16, 15, 17, 14, 17, 15, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 240 [15, 15, 15, 19, 15, 16, 16, 17, 16, 13, 14, 16, 17, 17, 17, 15, 16, 16, 16, 14, 17, 15, 14, 19, 21, 16, 17, 17, 16, 18, 14, 15, 17, 16, 15, 17, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 280 [16, 15, 14, 16, 16, 15, 15, 17, 15, 16, 15, 17, 15, 16, 16, 14, 16, 17, 16, 15, 16, 15, 17, 16, 15, 15, 15, 16, 16, 15, 14, 16, 16, 17, 16, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 320 [17, 15, 15, 14, 15, 17, 16, 16, 15, 15, 17, 16, 16, 15, 17, 15, 17, 17, 15, 14, 16, 18, 15, 16, 15, 15, 18, 16, 14, 15, 15, 15, 16, 14, 16, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 360 [20, 15, 16, 16, 16, 15, 15, 14, 17, 16, 17, 16, 16, 14, 16, 15, 15, 15, 15, 16, 17, 15, 15, 16, 15, 15, 19, 15, 15, 16, 16, 16, 16, 17, 15, 17, 16, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 400 [15, 17, 18, 15, 17, 17, 15, 16, 16, 16, 16, 17, 14, 18, 15, 15, 17, 17, 14, 15, 18, 14, 14, 13, 16, 15, 15, 16, 14, 16, 15, 14, 14, 16, 15, 14, 17, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 487 440 [15, 15, 16, 15, 17, 14, 16, 15, 16, 14, 15, 18, 20, 16, 16, 15, 16, 14, 14, 16, 15, 16, 15, 16, 15, 15, 18, 17, 20, 17, 15, 14, 14, 15, 16, 15, 15, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 488
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 487 480 [18, 17, 14, 14, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 488
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 488 0 [18, 16, 15, 15, 15, 14, 19, 17, 15, 18, 15, 14, 16, 15, 15, 17, 14, 15, 19, 15, 15, 16, 17, 18, 15, 18, 16, 15, 16, 16, 19, 17, 17, 15, 17, 15, 19, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 488 40 [16, 15, 15, 16, 15, 15, 16, 17, 18, 14, 17, 15, 17, 15, 18, 16, 15, 14, 18, 14, 15, 15, 17, 15, 17, 14, 16, 14, 16, 15, 17, 15, 16, 15, 17, 17, 19, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 488 80 [17, 16, 17, 17, 17, 16, 17, 15, 16, 16, 18, 17, 18, 15, 15, 15, 18, 18, 15, 18, 15, 16, 17, 14, 16, 15, 15, 18, 16, 16, 17, 15, 16, 17, 15, 13, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 488 120 [14, 14, 15, 14, 17, 19, 16, 14, 14, 17, 14, 17, 15, 14, 16, 16, 17, 16, 15, 14, 16, 14, 16, 18, 15, 16, 17, 16, 15, 17, 16, 15, 16, 18, 15, 17, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 191
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 488 160 [17, 16, 18, 15, 15, 17, 15, 16, 16, 16, 16, 16, 14, 16, 17, 15, 14, 14, 14, 15, 17, 16, 16, 16, 16, 17, 16, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h191 : y < 192
    · obtain rfl : y = 191 := by omega
      exact good_of_flags (n := 14) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h192 : y < 232
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 488 192 [16, 14, 15, 15, 15, 16, 16, 14, 15, 17, 15, 14, 17, 15, 15, 16, 16, 14, 14, 17, 16, 16, 19, 15, 15, 16, 15, 16, 16, 19, 16, 17, 18, 14, 17, 17, 14, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h232 : y < 272
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 488 232 [15, 16, 15, 16, 14, 14, 14, 14, 13, 16, 16, 15, 16, 14, 15, 16, 17, 16, 15, 15, 16, 17, 16, 21, 17, 16, 15, 16, 14, 16, 17, 17, 17, 17, 15, 16, 16, 18, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h272 : y < 312
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 488 272 [15, 16, 15, 17, 15, 18, 15, 15, 17, 16, 17, 16, 16, 15, 14, 16, 17, 13, 16, 16, 16, 14, 18, 15, 16, 16, 14, 16, 14, 15, 19, 17, 17, 15, 16, 19, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h312 : y < 352
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 488 312 [16, 15, 17, 16, 15, 18, 17, 17, 19, 14, 16, 16, 14, 15, 15, 14, 16, 16, 16, 14, 15, 15, 17, 18, 18, 16, 15, 14, 16, 16, 14, 16, 17, 17, 17, 22, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h352 : y < 392
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 488 352 [17, 17, 15, 15, 15, 16, 16, 13, 15, 15, 14, 15, 14, 17, 17, 15, 17, 17, 14, 16, 15, 15, 15, 17, 17, 15, 13, 18, 17, 15, 15, 16, 16, 15, 15, 18, 15, 20, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h392 : y < 432
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 488 392 [14, 15, 15, 15, 17, 17, 18, 16, 15, 16, 17, 17, 17, 17, 16, 17, 16, 16, 15, 14, 16, 15, 16, 18, 15, 16, 18, 16, 14, 17, 19, 14, 16, 15, 14, 16, 14, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h432 : y < 472
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 488 432 [15, 14, 13, 15, 18, 15, 17, 15, 21, 15, 17, 14, 14, 17, 15, 16, 17, 15, 17, 16, 19, 16, 14, 15, 15, 17, 18, 15, 16, 17, 16, 18, 17, 16, 17, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h472 : y < 489
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 488 472 [15, 17, 16, 16, 13, 14, 19, 19, 14, 14, 16, 15, 15, 18, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 489
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 0 [19, 15, 16, 15, 19, 16, 16, 16, 16, 17, 15, 16, 16, 15, 17, 15, 15, 20, 16, 16, 15, 14, 16, 14, 17, 18, 17, 14, 15, 17, 14, 17, 17, 14, 16, 16, 18, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 40 [16, 16, 16, 15, 16, 18, 16, 16, 16, 15, 14, 16, 16, 17, 15, 19, 16, 15, 15, 16, 14, 14, 15, 15, 16, 16, 14, 15, 17, 15, 15, 16, 16, 16, 16, 17, 15, 13, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 80 [16, 16, 15, 17, 17, 15, 16, 15, 17, 15, 17, 16, 15, 16, 15, 18, 18, 16, 16, 16, 17, 15, 16, 15, 16, 15, 15, 18, 16, 15, 15, 16, 15, 15, 15, 16, 23, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 120 [15, 15, 15, 14, 15, 16, 16, 15, 15, 16, 14, 17, 17, 19, 17, 15, 16, 15, 16, 14, 14, 16, 16, 16, 16, 15, 17, 17, 16, 17, 15, 19, 15, 15, 17, 14, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 160 [15, 15, 15, 15, 16, 18, 15, 15, 16, 16, 15, 15, 17, 17, 15, 15, 15, 15, 15, 14, 15, 17, 16, 16, 15, 18, 15, 16, 14, 15, 17, 16, 15, 14, 19, 16, 17, 18, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 200 [16, 16, 15, 17, 15, 18, 17, 15, 19, 17, 17, 14, 16, 16, 14, 17, 15, 14, 18, 16, 15, 15, 16, 15, 16, 15, 16, 17, 19, 16, 16, 15, 15, 16, 16, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 240 [14, 16, 15, 16, 15, 16, 17, 15, 15, 15, 14, 16, 18, 15, 17, 14, 15, 15, 18, 16, 15, 16, 17, 15, 18, 15, 15, 17, 15, 18, 14, 14, 15, 16, 15, 15, 19, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 280 [16, 15, 14, 17, 16, 17, 16, 17, 15, 14, 17, 18, 14, 16, 15, 16, 16, 15, 15, 16, 15, 16, 16, 16, 14, 17, 14, 17, 15, 15, 15, 15, 16, 15, 16, 15, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 320 [15, 16, 16, 15, 16, 17, 15, 17, 16, 16, 16, 16, 16, 16, 16, 17, 16, 16, 15, 14, 20, 16, 16, 15, 15, 17, 17, 16, 14, 15, 13, 19, 16, 15, 15, 14, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 360 [15, 14, 17, 23, 18, 14, 16, 15, 15, 15, 16, 16, 14, 15, 15, 16, 15, 17, 15, 15, 16, 14, 17, 16, 15, 17, 16, 16, 15, 14, 16, 16, 15, 15, 16, 16, 18, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 400 [16, 15, 18, 15, 17, 16, 16, 18, 16, 17, 16, 16, 14, 18, 16, 16, 15, 16, 15, 16, 15, 16, 15, 15, 17, 17, 13, 17, 14, 17, 16, 18, 15, 15, 16, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 489 440 [14, 16, 15, 16, 15, 16, 16, 15, 17, 15, 15, 16, 15, 16, 16, 14, 16, 14, 16, 15, 16, 15, 16, 16, 15, 14, 17, 15, 18, 16, 16, 16, 15, 17, 16, 15, 17, 15, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 490
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 489 480 [16, 16, 15, 18, 15, 15, 16, 15, 19, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 490
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 0 [17, 17, 17, 16, 15, 18, 17, 16, 15, 17, 22, 15, 15, 16, 16, 15, 15, 16, 16, 15, 15, 17, 14, 15, 16, 16, 15, 15, 14, 19, 16, 16, 14, 15, 19, 16, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 40 [18, 14, 15, 16, 16, 16, 19, 18, 16, 16, 16, 15, 16, 18, 19, 16, 17, 16, 15, 17, 17, 17, 15, 17, 18, 16, 14, 17, 17, 15, 15, 15, 16, 14, 16, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 80 [16, 16, 16, 16, 16, 16, 16, 15, 15, 16, 15, 18, 16, 16, 14, 14, 16, 17, 16, 14, 15, 14, 16, 15, 18, 14, 15, 17, 15, 16, 16, 18, 16, 16, 16, 18, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 120 [15, 16, 14, 17, 16, 15, 18, 15, 15, 16, 19, 17, 15, 16, 15, 15, 16, 19, 16, 16, 18, 19, 16, 16, 17, 15, 15, 15, 19, 16, 14, 14, 18, 15, 15, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 160 [14, 15, 15, 15, 15, 15, 15, 15, 14, 16, 15, 14, 16, 16, 15, 17, 17, 15, 18, 16, 15, 15, 16, 17, 19, 15, 16, 18, 15, 14, 16, 16, 18, 16, 16, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 200 [15, 19, 16, 16, 15, 15, 15, 16, 15, 19, 16, 18, 14, 16, 14, 14, 18, 16, 15, 17, 15, 15, 16, 17, 15, 17, 15, 16, 22, 14, 16, 15, 15, 15, 14, 17, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 240 [16, 17, 15, 16, 14, 15, 15, 16, 16, 15, 16, 17, 15, 16, 17, 19, 14, 16, 15, 16, 16, 17, 16, 14, 18, 16, 15, 14, 15, 15, 16, 16, 17, 14, 14, 16, 20, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 280 [18, 15, 15, 15, 14, 15, 16, 15, 17, 14, 14, 16, 15, 15, 15, 14, 16, 15, 16, 15, 14, 16, 16, 15, 16, 16, 17, 15, 15, 22, 15, 14, 17, 15, 17, 16, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 320 [15, 16, 16, 15, 16, 15, 18, 17, 17, 18, 21, 18, 16, 14, 14, 16, 17, 14, 15, 17, 16, 15, 17, 14, 16, 18, 16, 19, 16, 15, 15, 16, 18, 16, 15, 14, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 360 [15, 14, 15, 15, 15, 17, 15, 18, 15, 16, 16, 15, 15, 17, 15, 16, 16, 16, 14, 16, 17, 15, 16, 19, 14, 15, 15, 16, 15, 15, 16, 15, 16, 15, 18, 13, 17, 15, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 400 [18, 16, 16, 15, 14, 15, 17, 14, 16, 17, 16, 16, 14, 15, 17, 17, 16, 15, 17, 16, 15, 14, 16, 17, 16, 15, 16, 15, 15, 18, 15, 15, 18, 16, 15, 17, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 490 440 [19, 16, 14, 15, 15, 15, 16, 14, 16, 15, 17, 18, 19, 16, 15, 17, 16, 16, 17, 15, 16, 15, 17, 18, 17, 15, 15, 17, 15, 17, 15, 15, 15, 15, 17, 15, 14, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 491
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 490 480 [17, 16, 16, 15, 16, 15, 15, 16, 16, 22, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 491
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 0 [20, 16, 17, 16, 18, 16, 14, 16, 16, 15, 16, 15, 14, 16, 15, 17, 15, 17, 15, 17, 16, 14, 14, 14, 17, 17, 13, 14, 15, 15, 15, 16, 15, 16, 15, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 40 [15, 16, 17, 16, 17, 14, 17, 16, 20, 16, 14, 15, 13, 16, 16, 15, 19, 19, 17, 18, 16, 14, 15, 17, 15, 17, 15, 15, 16, 15, 16, 17, 16, 17, 15, 16, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 80 [16, 16, 14, 17, 15, 16, 16, 17, 20, 16, 16, 15, 16, 16, 15, 15, 14, 17, 17, 16, 15, 15, 16, 17, 15, 20, 16, 18, 15, 15, 16, 17, 16, 15, 17, 14, 17, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 120 [16, 16, 17, 16, 16, 18, 14, 16, 16, 15, 16, 15, 16, 16, 15, 15, 15, 16, 14, 15, 15, 17, 16, 14, 14, 16, 16, 15, 14, 14, 16, 16, 16, 16, 15, 15, 16, 15, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 160 [15, 14, 16, 17, 17, 16, 14, 16, 16, 16, 16, 13, 16, 16, 15, 18, 16, 15, 17, 15, 16, 16, 17, 16, 16, 17, 17, 15, 17, 16, 15, 15, 16, 17, 16, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 200 [18, 15, 17, 15, 17, 15, 15, 15, 17, 15, 14, 14, 15, 17, 16, 15, 15, 15, 15, 15, 17, 15, 15, 15, 15, 18, 20, 15, 16, 15, 14, 15, 15, 14, 16, 15, 16, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 240 [18, 17, 17, 15, 18, 15, 15, 18, 15, 17, 15, 18, 16, 15, 16, 14, 16, 15, 15, 15, 16, 14, 16, 16, 15, 14, 14, 16, 15, 17, 17, 14, 14, 15, 14, 17, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 280 [18, 15, 14, 16, 14, 16, 19, 17, 16, 14, 20, 16, 16, 16, 16, 17, 15, 16, 15, 14, 15, 17, 16, 16, 18, 15, 15, 15, 16, 16, 17, 16, 16, 15, 18, 18, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 320 [16, 15, 16, 15, 17, 16, 14, 15, 14, 17, 14, 16, 17, 15, 17, 16, 15, 15, 15, 17, 14, 15, 16, 14, 16, 14, 15, 18, 15, 13, 16, 16, 17, 15, 17, 17, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 360 [18, 15, 15, 18, 16, 16, 17, 16, 17, 16, 15, 16, 17, 15, 15, 15, 16, 17, 15, 18, 18, 17, 15, 14, 15, 17, 17, 14, 15, 16, 15, 15, 16, 18, 15, 14, 17, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 400 [16, 17, 15, 16, 15, 18, 16, 15, 16, 17, 14, 16, 19, 16, 15, 15, 16, 16, 14, 18, 16, 16, 16, 16, 16, 17, 19, 19, 16, 17, 16, 15, 19, 18, 15, 16, 14, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 480
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 491 440 [15, 16, 16, 15, 14, 15, 15, 16, 14, 14, 15, 16, 16, 16, 16, 16, 14, 15, 17, 15, 15, 14, 15, 16, 17, 14, 16, 14, 15, 18, 15, 14, 16, 16, 16, 14, 15, 14, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h480 : y < 492
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 491 480 [17, 16, 15, 15, 15, 17, 15, 14, 16, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
