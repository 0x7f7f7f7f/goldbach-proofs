import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL25 : List Nat := [456, 457, 458, 459, 460, 461, 462, 463, 464]

set_option maxHeartbeats 0 in
theorem rowsOK25 : ∀ t ∈ rowsL25, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 456
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 456 0 [16, 17, 14, 16, 15, 16, 15, 15, 16, 15, 15, 16, 15, 14, 17, 16, 16, 18, 15, 17, 15, 15, 14, 18, 16, 17, 15, 15, 16, 16, 15, 16, 16, 15, 16, 17, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 456 40 [14, 16, 17, 15, 18, 17, 15, 15, 14, 19, 16, 15, 18, 16, 15, 16, 15, 16, 14, 16, 16, 17, 17, 14, 18, 18, 16, 15, 15, 17, 15, 15, 15, 17, 17, 17, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 456 80 [16, 16, 15, 16, 16, 16, 18, 16, 17, 16, 17, 14, 14, 18, 19, 15, 18, 15, 19, 19, 15, 15, 16, 16, 17, 19, 18, 16, 18, 15, 14, 15, 16, 16, 17, 18, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 456 120 [15, 16, 16, 16, 14, 14, 18, 16, 16, 15, 14, 14, 17, 15, 16, 15, 16, 18, 16, 16, 16, 15, 13, 16, 18, 17, 15, 16, 16, 15, 19, 16, 15, 14, 17, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 456 160 [16, 16, 16, 16, 14, 17, 16, 17, 16, 15, 15, 15, 18, 17, 16, 16, 15, 17, 15, 15, 16, 15, 16, 16, 16, 14, 15, 17, 16, 16, 17, 15, 16, 14, 17, 19, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 456 200 [17, 15, 15, 15, 17, 17, 16, 15, 15, 15, 17, 15, 16, 14, 15, 16, 17, 15, 15, 15, 16, 16, 16, 15, 15, 15, 16, 16, 16, 18, 16, 14, 16, 16, 15, 15, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 456 240 [17, 15, 15, 18, 16, 19, 15, 14, 15, 16, 15, 17, 15, 16, 15, 18, 15, 17, 16, 16, 16, 17, 15, 15, 15, 16, 16, 17, 15, 18, 18, 15, 17, 18, 18, 17, 18, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 456 280 [15, 14, 14, 16, 14, 15, 15, 14, 17, 18, 15, 14, 14, 15, 19, 14, 15, 17, 16, 17, 17, 15, 15, 13, 15, 15, 19, 14, 14, 15, 19, 15, 18, 18, 15, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 456 320 [15, 17, 18, 17, 15, 17, 16, 19, 18, 16, 15, 18, 19, 14, 16, 15, 14, 18, 16, 15, 17, 15, 14, 15, 15, 15, 16, 17, 16, 16, 16, 18, 16, 16, 15, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 456 360 [15, 16, 17, 15, 14, 15, 16, 16, 14, 16, 16, 15, 14, 17, 19, 15, 16, 16, 14, 17, 15, 15, 17, 15, 16, 16, 17, 16, 15, 16, 15, 15, 16, 19, 15, 16, 16, 14, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 456 400 [16, 16, 16, 17, 16, 16, 15, 15, 15, 15, 16, 15, 15, 16, 18, 14, 15, 14, 15, 15, 16, 18, 16, 18, 14, 16, 20, 17, 16, 16, 15, 20, 15, 15, 15, 15, 15, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 457
    · exact chkR_good' (L := 17) gsOK
        (show chkR gs 456 440 [14, 17, 16, 16, 19, 15, 16, 18, 14, 17, 17, 15, 20, 16, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 457
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 457 0 [19, 16, 16, 19, 16, 15, 15, 18, 16, 14, 16, 17, 16, 17, 16, 16, 15, 14, 15, 16, 15, 14, 16, 14, 15, 15, 16, 17, 15, 16, 17, 15, 13, 17, 14, 17, 15, 18, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 457 40 [14, 16, 17, 15, 17, 16, 16, 16, 15, 16, 16, 15, 15, 16, 18, 17, 15, 17, 19, 15, 15, 17, 15, 15, 16, 21, 17, 18, 17, 15, 17, 14, 17, 15, 15, 15, 20, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 457 80 [14, 15, 15, 17, 17, 15, 16, 15, 15, 19, 16, 17, 14, 13, 17, 16, 15, 16, 17, 16, 17, 17, 15, 15, 17, 15, 15, 14, 16, 15, 17, 17, 15, 14, 16, 16, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 457 120 [13, 14, 17, 14, 16, 17, 16, 19, 18, 16, 15, 15, 18, 15, 15, 18, 16, 19, 15, 15, 15, 17, 16, 17, 17, 15, 17, 14, 14, 16, 16, 14, 16, 15, 15, 16, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 457 160 [18, 16, 16, 14, 16, 16, 17, 20, 18, 15, 15, 15, 15, 17, 16, 16, 15, 14, 17, 17, 15, 15, 14, 16, 18, 17, 17, 19, 15, 16, 17, 17, 14, 15, 18, 17, 18, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 457 200 [18, 16, 14, 13, 18, 15, 15, 16, 15, 14, 17, 15, 15, 14, 14, 14, 15, 16, 15, 15, 16, 15, 17, 16, 15, 16, 15, 19, 17, 19, 18, 15, 15, 15, 15, 13, 17, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 457 240 [17, 17, 16, 15, 16, 18, 16, 15, 16, 16, 16, 16, 15, 14, 16, 16, 16, 16, 15, 17, 16, 18, 18, 14, 14, 16, 15, 17, 14, 15, 15, 16, 17, 15, 18, 15, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 457 280 [16, 16, 18, 17, 17, 14, 17, 16, 15, 18, 15, 15, 14, 16, 15, 15, 15, 18, 17, 16, 16, 18, 17, 15, 16, 19, 14, 14, 17, 16, 17, 15, 15, 14, 16, 17, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 457 320 [17, 15, 14, 15, 15, 15, 16, 14, 15, 14, 15, 15, 16, 15, 15, 15, 15, 16, 15, 18, 14, 15, 15, 17, 17, 19, 14, 15, 14, 15, 15, 18, 16, 15, 19, 17, 17, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 457 360 [16, 16, 17, 18, 16, 15, 17, 16, 16, 17, 16, 16, 18, 16, 14, 16, 15, 17, 15, 15, 17, 19, 15, 15, 16, 15, 15, 16, 16, 16, 18, 16, 16, 17, 14, 15, 14, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 457 400 [17, 14, 14, 15, 17, 16, 15, 16, 16, 15, 19, 16, 17, 17, 17, 15, 17, 21, 14, 14, 17, 18, 20, 16, 16, 18, 14, 17, 14, 15, 16, 16, 15, 16, 15, 15, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 458
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 457 440 [15, 15, 16, 18, 16, 16, 14, 14, 14, 16, 16, 14, 17, 15, 18, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 458
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 458 0 [17, 15, 15, 16, 18, 15, 15, 15, 14, 15, 17, 15, 15, 14, 17, 16, 15, 14, 19, 16, 15, 17, 15, 17, 15, 16, 19, 16, 16, 14, 17, 14, 14, 15, 16, 17, 15, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 458 40 [15, 16, 16, 16, 18, 15, 16, 16, 17, 15, 16, 15, 15, 15, 15, 17, 16, 14, 16, 17, 17, 16, 15, 15, 16, 18, 16, 16, 16, 15, 16, 15, 15, 17, 18, 15, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 458 80 [15, 15, 16, 16, 15, 14, 15, 15, 17, 14, 16, 15, 14, 16, 17, 16, 15, 15, 15, 16, 14, 18, 15, 15, 14, 14, 17, 17, 17, 16, 17, 16, 16, 13, 16, 16, 18, 18, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 458 120 [16, 14, 17, 17, 16, 16, 15, 15, 15, 16, 14, 15, 15, 17, 16, 16, 14, 18, 14, 17, 15, 16, 14, 14, 16, 16, 17, 19, 15, 18, 16, 15, 15, 17, 15, 18, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 458 160 [15, 16, 15, 13, 16, 17, 14, 18, 15, 16, 16, 17, 20, 15, 14, 15, 16, 15, 17, 15, 18, 16, 15, 16, 15, 16, 18, 15, 16, 16, 17, 16, 15, 16, 16, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 458 200 [15, 15, 15, 16, 15, 17, 15, 15, 17, 15, 18, 17, 15, 15, 18, 17, 16, 16, 18, 17, 15, 15, 16, 17, 16, 15, 15, 14, 15, 16, 16, 15, 15, 16, 16, 14, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 458 240 [18, 17, 15, 16, 16, 14, 16, 17, 15, 16, 15, 17, 15, 15, 16, 17, 17, 15, 16, 15, 15, 15, 16, 14, 13, 16, 16, 17, 15, 16, 15, 17, 15, 15, 15, 15, 15, 15, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 458 280 [15, 16, 17, 16, 15, 14, 17, 14, 14, 15, 16, 15, 17, 15, 17, 19, 19, 17, 17, 14, 16, 17, 15, 16, 13, 18, 17, 18, 14, 16, 17, 17, 16, 16, 15, 16, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 458 320 [15, 16, 15, 15, 18, 14, 15, 16, 15, 15, 15, 16, 16, 17, 17, 14, 15, 14, 15, 15, 16, 16, 15, 16, 17, 15, 14, 14, 15, 14, 16, 14, 16, 15, 16, 15, 20, 14, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 458 360 [16, 17, 17, 16, 15, 17, 17, 15, 15, 17, 16, 17, 16, 16, 19, 13, 16, 16, 16, 15, 14, 15, 16, 15, 16, 16, 15, 16, 16, 15, 17, 17, 16, 17, 16, 19, 17, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 458 400 [16, 16, 16, 15, 16, 15, 15, 15, 19, 15, 18, 15, 16, 15, 19, 15, 16, 17, 15, 14, 18, 16, 14, 15, 22, 15, 15, 18, 16, 16, 15, 16, 15, 17, 17, 17, 15, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 459
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 458 440 [17, 16, 16, 16, 18, 16, 18, 14, 17, 16, 15, 15, 17, 16, 15, 17, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 459
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 459 0 [17, 16, 14, 14, 15, 17, 15, 16, 15, 15, 16, 16, 15, 15, 18, 17, 15, 16, 18, 19, 16, 15, 18, 19, 16, 15, 17, 15, 15, 18, 15, 14, 19, 16, 16, 16, 18, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 459 40 [17, 14, 15, 15, 19, 15, 16, 18, 16, 16, 17, 15, 17, 15, 15, 15, 15, 17, 15, 16, 17, 16, 15, 15, 16, 15, 16, 15, 18, 16, 15, 15, 15, 16, 14, 16, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 459 80 [15, 16, 15, 15, 15, 16, 16, 15, 16, 17, 15, 14, 15, 17, 16, 16, 15, 16, 17, 16, 15, 16, 15, 15, 16, 15, 16, 16, 15, 16, 15, 16, 14, 15, 14, 16, 15, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 459 120 [14, 17, 17, 19, 17, 15, 14, 18, 17, 15, 16, 17, 16, 17, 15, 16, 15, 16, 16, 18, 15, 18, 15, 15, 14, 15, 16, 15, 17, 17, 16, 16, 14, 14, 18, 15, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 459 160 [17, 15, 15, 17, 18, 16, 18, 16, 16, 16, 16, 17, 18, 15, 16, 16, 16, 13, 16, 18, 16, 14, 19, 16, 15, 15, 16, 15, 16, 16, 15, 15, 17, 17, 17, 15, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 459 200 [18, 16, 18, 18, 16, 15, 17, 16, 21, 14, 22, 15, 17, 14, 14, 16, 15, 15, 17, 19, 15, 15, 17, 14, 15, 18, 17, 17, 17, 16, 17, 18, 18, 17, 18, 15, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 459 240 [16, 15, 16, 16, 18, 18, 16, 17, 15, 16, 15, 14, 15, 15, 15, 16, 17, 14, 15, 14, 16, 16, 16, 18, 17, 14, 18, 20, 16, 16, 15, 15, 15, 18, 15, 13, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 459 280 [14, 16, 14, 16, 15, 14, 15, 14, 18, 16, 16, 15, 15, 17, 17, 14, 16, 15, 14, 15, 16, 16, 16, 15, 16, 16, 16, 14, 15, 14, 17, 15, 17, 14, 16, 15, 18, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 459 320 [17, 18, 16, 15, 15, 15, 15, 17, 17, 17, 15, 17, 15, 14, 19, 15, 15, 17, 14, 19, 21, 15, 16, 15, 18, 13, 15, 16, 13, 16, 18, 16, 17, 16, 16, 15, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 459 360 [15, 16, 16, 14, 14, 16, 17, 17, 14, 15, 15, 16, 17, 15, 15, 16, 16, 18, 14, 17, 17, 15, 17, 17, 17, 15, 15, 15, 18, 15, 17, 15, 15, 17, 17, 16, 17, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 459 400 [16, 15, 15, 15, 15, 17, 16, 15, 15, 15, 16, 16, 17, 17, 17, 14, 16, 14, 15, 17, 16, 16, 15, 16, 16, 14, 17, 17, 17, 13, 14, 16, 16, 17, 14, 14, 16, 15, 17, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 460
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 459 440 [17, 15, 17, 16, 17, 17, 16, 17, 16, 16, 15, 15, 15, 16, 17, 17, 17, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 460
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 460 0 [17, 17, 15, 16, 14, 16, 16, 15, 16, 14, 15, 15, 16, 17, 16, 17, 19, 17, 14, 14, 16, 17, 15, 17, 15, 18, 16, 16, 17, 17, 15, 17, 17, 17, 17, 15, 17, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 460 40 [16, 18, 17, 18, 16, 15, 15, 15, 16, 17, 15, 15, 15, 14, 16, 15, 15, 16, 14, 15, 14, 16, 16, 16, 17, 15, 16, 16, 19, 17, 15, 15, 15, 15, 15, 18, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 460 80 [19, 15, 15, 19, 15, 16, 15, 16, 18, 15, 15, 15, 17, 18, 16, 15, 17, 17, 16, 15, 16, 17, 17, 16, 15, 15, 15, 15, 15, 14, 16, 16, 16, 16, 16, 15, 14, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 460 120 [14, 15, 15, 14, 15, 18, 16, 16, 17, 14, 15, 17, 16, 17, 16, 15, 16, 16, 18, 14, 17, 15, 17, 15, 18, 16, 18, 15, 16, 15, 16, 14, 15, 17, 15, 18, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 460 160 [17, 15, 15, 17, 14, 16, 14, 16, 17, 15, 15, 17, 15, 16, 14, 14, 14, 17, 15, 15, 17, 14, 16, 17, 16, 14, 15, 18, 18, 19, 16, 16, 17, 13, 16, 16, 15, 14, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 460 200 [14, 16, 15, 15, 15, 19, 15, 18, 16, 21, 17, 17, 15, 16, 16, 15, 16, 15, 17, 16, 14, 15, 16, 17, 15, 16, 16, 15, 16, 15, 15, 14, 16, 17, 17, 15, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 460 240 [14, 15, 14, 15, 16, 15, 16, 14, 14, 16, 16, 14, 15, 14, 14, 17, 17, 14, 16, 16, 17, 16, 19, 14, 16, 15, 17, 14, 16, 17, 18, 15, 19, 15, 14, 17, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 460 280 [14, 16, 15, 16, 16, 16, 14, 17, 17, 15, 15, 15, 15, 16, 17, 15, 15, 14, 16, 17, 15, 16, 16, 17, 15, 18, 16, 16, 15, 16, 16, 16, 15, 16, 15, 17, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 460 320 [16, 18, 14, 16, 15, 16, 15, 17, 15, 16, 16, 15, 16, 17, 15, 16, 16, 15, 16, 18, 17, 16, 16, 15, 15, 15, 17, 15, 15, 15, 17, 17, 17, 15, 17, 16, 15, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 460 360 [18, 15, 15, 17, 17, 16, 15, 14, 15, 17, 15, 14, 16, 16, 16, 16, 14, 15, 18, 15, 15, 16, 16, 16, 16, 15, 16, 15, 16, 15, 17, 16, 17, 15, 17, 16, 15, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 460 400 [16, 16, 15, 18, 15, 16, 17, 16, 16, 16, 19, 14, 16, 16, 13, 17, 16, 15, 15, 14, 14, 16, 15, 16, 14, 17, 16, 15, 16, 15, 16, 15, 16, 17, 14, 15, 14, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 461
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 460 440 [14, 15, 16, 15, 16, 15, 16, 16, 15, 17, 17, 16, 17, 18, 16, 16, 15, 15, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 461
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 461 0 [16, 15, 15, 14, 15, 16, 19, 14, 15, 15, 17, 21, 17, 16, 15, 15, 14, 15, 14, 14, 17, 17, 18, 16, 17, 15, 16, 16, 19, 16, 16, 16, 15, 15, 15, 18, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 461 40 [15, 16, 14, 16, 16, 15, 17, 14, 16, 15, 17, 16, 15, 15, 16, 17, 16, 15, 14, 20, 18, 14, 16, 14, 15, 14, 16, 17, 17, 14, 17, 16, 15, 14, 15, 14, 16, 18, 20, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 461 80 [17, 15, 20, 16, 15, 14, 16, 18, 16, 16, 17, 16, 15, 16, 17, 14, 16, 17, 15, 19, 17, 16, 16, 14, 15, 16, 18, 16, 15, 16, 15, 16, 17, 15, 14, 17, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 461 120 [13, 17, 14, 17, 16, 17, 17, 15, 15, 16, 15, 14, 19, 16, 19, 16, 15, 15, 14, 15, 15, 15, 17, 15, 16, 17, 14, 15, 14, 15, 15, 17, 19, 17, 16, 17, 14, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 461 160 [15, 19, 18, 16, 16, 15, 16, 15, 14, 16, 15, 14, 17, 15, 15, 15, 16, 15, 16, 14, 14, 14, 17, 16, 15, 15, 16, 14, 16, 16, 17, 15, 15, 15, 16, 17, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 461 200 [17, 21, 15, 18, 17, 16, 19, 15, 17, 15, 17, 18, 19, 17, 16, 15, 17, 15, 16, 14, 15, 16, 15, 17, 15, 15, 15, 15, 15, 15, 15, 15, 17, 16, 15, 14, 18, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 461 240 [14, 13, 16, 15, 15, 14, 14, 16, 15, 15, 16, 16, 16, 16, 17, 14, 15, 17, 15, 14, 15, 18, 16, 17, 16, 16, 17, 18, 16, 16, 16, 18, 16, 14, 15, 14, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 461 280 [16, 14, 16, 16, 15, 17, 16, 16, 16, 15, 15, 16, 17, 17, 16, 17, 14, 16, 15, 16, 17, 17, 15, 15, 15, 15, 14, 17, 15, 15, 17, 15, 14, 15, 14, 15, 17, 15, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 461 320 [17, 15, 16, 16, 16, 16, 18, 20, 16, 16, 15, 15, 16, 15, 15, 15, 16, 15, 17, 14, 17, 16, 15, 20, 16, 17, 17, 17, 14, 24, 15, 14, 19, 15, 15, 15, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 461 360 [18, 15, 15, 14, 16, 14, 19, 15, 16, 15, 16, 17, 16, 16, 15, 15, 15, 16, 15, 16, 16, 15, 14, 18, 15, 14, 15, 17, 18, 16, 15, 16, 18, 14, 16, 16, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 461 400 [15, 16, 15, 15, 15, 18, 17, 17, 16, 15, 18, 16, 14, 17, 16, 15, 19, 19, 16, 16, 16, 16, 17, 15, 14, 17, 16, 16, 19, 16, 17, 15, 16, 17, 15, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 462
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 461 440 [15, 17, 15, 16, 15, 16, 17, 16, 16, 17, 15, 14, 17, 17, 15, 16, 16, 16, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 462
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 462 0 [16, 16, 15, 14, 16, 14, 17, 15, 16, 16, 15, 15, 15, 15, 15, 16, 14, 16, 15, 15, 16, 18, 17, 14, 16, 16, 15, 17, 16, 16, 15, 15, 15, 16, 16, 15, 13, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 462 40 [15, 14, 16, 15, 16, 16, 15, 16, 14, 16, 15, 17, 16, 17, 16, 17, 15, 17, 15, 16, 15, 15, 17, 15, 17, 16, 18, 17, 16, 15, 16, 16, 16, 15, 16, 18, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 462 80 [16, 14, 15, 16, 14, 15, 17, 14, 15, 17, 14, 16, 15, 16, 17, 17, 14, 14, 17, 17, 15, 16, 15, 17, 15, 15, 14, 16, 17, 15, 14, 16, 16, 14, 16, 15, 18, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 462 120 [16, 15, 14, 16, 15, 18, 17, 16, 15, 16, 13, 16, 17, 15, 16, 15, 16, 15, 16, 17, 14, 18, 17, 17, 15, 14, 16, 15, 15, 17, 15, 16, 15, 16, 15, 15, 17, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 462 160 [15, 19, 16, 17, 17, 17, 16, 16, 14, 16, 14, 17, 17, 16, 17, 15, 16, 17, 16, 18, 15, 16, 15, 15, 14, 17, 14, 16, 15, 16, 16, 15, 16, 15, 17, 14, 17, 19, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 462 200 [15, 15, 16, 15, 17, 16, 16, 16, 16, 14, 15, 15, 15, 15, 15, 15, 17, 16, 13, 14, 16, 15, 17, 17, 16, 16, 15, 15, 16, 15, 15, 15, 15, 16, 18, 16, 17, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 462 240 [17, 16, 15, 16, 15, 17, 15, 15, 18, 17, 16, 14, 16, 17, 18, 16, 16, 15, 17, 15, 18, 18, 14, 15, 16, 16, 15, 16, 15, 14, 15, 15, 17, 15, 15, 14, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 462 280 [15, 16, 14, 17, 15, 16, 16, 16, 15, 17, 13, 18, 15, 15, 18, 18, 15, 17, 15, 17, 15, 17, 13, 16, 17, 15, 15, 19, 15, 15, 15, 18, 14, 14, 15, 15, 16, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 462 320 [15, 16, 15, 17, 15, 15, 19, 17, 15, 16, 15, 15, 16, 16, 15, 14, 16, 16, 16, 15, 13, 15, 16, 14, 14, 15, 17, 17, 16, 17, 16, 15, 14, 15, 18, 17, 16, 17, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 462 360 [15, 16, 17, 15, 17, 17, 14, 18, 16, 16, 16, 16, 18, 15, 16, 15, 17, 15, 20, 14, 15, 15, 17, 17, 15, 16, 16, 17, 16, 15, 15, 18, 15, 16, 15, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 462 400 [15, 14, 15, 17, 15, 16, 15, 18, 15, 15, 17, 18, 14, 15, 16, 17, 15, 16, 15, 15, 17, 16, 16, 15, 15, 17, 15, 13, 16, 18, 13, 15, 16, 17, 14, 16, 15, 18, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 463
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 462 440 [14, 15, 16, 15, 16, 15, 17, 15, 16, 16, 14, 16, 15, 13, 19, 15, 16, 16, 13, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 463
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 463 0 [16, 16, 15, 18, 17, 20, 15, 14, 16, 16, 17, 15, 15, 18, 14, 14, 15, 16, 14, 15, 15, 19, 16, 14, 15, 17, 14, 16, 15, 18, 16, 15, 16, 15, 15, 16, 15, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 463 40 [14, 14, 16, 16, 18, 17, 17, 14, 16, 17, 16, 17, 15, 16, 15, 16, 18, 17, 15, 16, 16, 18, 15, 16, 17, 16, 16, 15, 19, 16, 15, 15, 15, 16, 15, 15, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 463 80 [15, 16, 15, 15, 15, 15, 17, 14, 16, 16, 14, 18, 18, 15, 15, 15, 16, 15, 15, 15, 16, 16, 14, 14, 15, 17, 17, 14, 15, 17, 17, 16, 17, 18, 16, 15, 18, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 463 120 [16, 18, 16, 19, 16, 15, 13, 17, 15, 17, 16, 15, 16, 16, 15, 16, 15, 16, 16, 15, 15, 17, 16, 15, 16, 16, 15, 16, 19, 17, 15, 17, 19, 14, 16, 15, 15, 19, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 463 160 [14, 17, 15, 22, 14, 16, 15, 15, 14, 16, 16, 17, 16, 16, 15, 16, 15, 16, 16, 16, 15, 20, 17, 17, 17, 17, 14, 15, 16, 19, 16, 17, 15, 15, 15, 15, 16, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 463 200 [16, 15, 14, 15, 16, 17, 15, 14, 15, 15, 18, 19, 15, 15, 14, 16, 16, 15, 17, 14, 13, 15, 16, 17, 15, 15, 15, 15, 15, 14, 14, 17, 15, 14, 17, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 463 240 [15, 16, 17, 17, 17, 18, 16, 15, 15, 17, 16, 17, 16, 17, 16, 17, 16, 15, 16, 17, 17, 15, 15, 15, 15, 15, 16, 15, 14, 14, 15, 16, 18, 18, 16, 17, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 463 280 [19, 15, 15, 15, 16, 14, 16, 16, 15, 15, 15, 15, 15, 16, 14, 16, 15, 16, 16, 17, 16, 16, 15, 15, 18, 18, 16, 17, 17, 15, 16, 15, 16, 16, 16, 15, 16, 18, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 463 320 [15, 16, 18, 15, 14, 17, 15, 15, 15, 17, 18, 14, 15, 17, 16, 15, 15, 15, 17, 17, 15, 14, 13, 18, 16, 16, 18, 14, 17, 16, 16, 14, 14, 15, 17, 16, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 463 360 [15, 16, 16, 15, 15, 18, 17, 15, 15, 16, 15, 16, 15, 15, 16, 18, 15, 15, 15, 17, 15, 14, 16, 17, 17, 16, 16, 15, 16, 18, 15, 18, 16, 15, 18, 17, 14, 18, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 463 400 [16, 14, 13, 15, 14, 16, 15, 14, 16, 16, 16, 19, 16, 14, 19, 17, 15, 14, 16, 16, 18, 15, 15, 15, 15, 17, 16, 16, 16, 15, 17, 17, 15, 16, 16, 16, 16, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 464
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 463 440 [18, 14, 19, 16, 16, 16, 15, 15, 18, 17, 14, 16, 16, 14, 17, 16, 16, 19, 15, 15, 18, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 464
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 464 0 [16, 15, 17, 20, 15, 18, 15, 17, 15, 15, 15, 17, 16, 15, 15, 14, 16, 17, 16, 15, 17, 15, 20, 17, 16, 20, 15, 18, 14, 16, 15, 14, 15, 17, 16, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 464 40 [16, 17, 15, 15, 15, 16, 16, 17, 16, 15, 17, 17, 16, 16, 16, 17, 16, 19, 15, 18, 17, 15, 17, 17, 17, 16, 17, 16, 15, 15, 16, 15, 17, 15, 14, 16, 14, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 464 80 [15, 15, 14, 15, 17, 15, 14, 15, 14, 15, 16, 15, 15, 17, 15, 17, 17, 15, 14, 15, 17, 16, 16, 16, 16, 17, 15, 15, 15, 17, 16, 18, 15, 15, 16, 17, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 464 120 [15, 15, 15, 16, 18, 15, 17, 22, 16, 15, 15, 16, 14, 17, 16, 14, 15, 15, 15, 22, 16, 14, 18, 15, 16, 16, 18, 16, 15, 16, 17, 17, 16, 14, 15, 15, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 464 160 [17, 17, 15, 21, 14, 16, 15, 16, 14, 15, 15, 15, 18, 17, 16, 15, 17, 21, 16, 15, 15, 15, 19, 15, 17, 16, 18, 14, 19, 14, 15, 16, 15, 16, 18, 16, 15, 15, 19, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 464 200 [14, 17, 16, 16, 15, 15, 16, 19, 14, 17, 14, 16, 15, 14, 15, 18, 16, 15, 15, 15, 20, 16, 15, 16, 16, 16, 15, 16, 15, 15, 16, 15, 15, 16, 18, 16, 16, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 464 240 [14, 17, 19, 15, 20, 18, 16, 15, 16, 19, 16, 18, 15, 15, 16, 19, 14, 15, 15, 18, 18, 15, 17, 14, 18, 15, 15, 15, 16, 12, 15, 14, 15, 18, 16, 16, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 464 280 [18, 15, 16, 15, 16, 18, 15, 14, 16, 14, 14, 14, 15, 17, 16, 16, 16, 16, 16, 17, 16, 14, 15, 15, 15, 18, 15, 16, 17, 18, 15, 17, 15, 17, 16, 18, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 464 320 [14, 17, 15, 15, 16, 15, 15, 15, 16, 14, 15, 17, 14, 16, 16, 15, 15, 16, 15, 14, 15, 16, 15, 15, 19, 15, 15, 16, 16, 17, 17, 16, 14, 15, 17, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 464 360 [16, 17, 14, 17, 17, 15, 16, 16, 17, 16, 13, 18, 15, 16, 15, 16, 17, 15, 14, 16, 16, 18, 16, 16, 16, 14, 17, 14, 17, 21, 15, 14, 15, 14, 15, 15, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 440
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 464 400 [15, 15, 13, 15, 19, 16, 16, 16, 16, 15, 15, 14, 15, 14, 16, 18, 17, 16, 16, 15, 15, 16, 16, 15, 16, 15, 18, 16, 18, 16, 16, 16, 17, 15, 16, 15, 20, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h440 : y < 465
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 464 440 [15, 17, 15, 15, 16, 17, 14, 16, 15, 16, 18, 14, 14, 15, 15, 16, 16, 15, 15, 15, 15, 14, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
