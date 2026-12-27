import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL18 : List Nat := [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394]

set_option maxHeartbeats 0 in
theorem rowsOK18 : ∀ t ∈ rowsL18, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 384
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 384 0 [15, 15, 15, 14, 18, 14, 17, 15, 15, 14, 16, 14, 15, 18, 15, 17, 16, 16, 15, 15, 15, 15, 15, 16, 15, 16, 15, 14, 15, 16, 16, 15, 17, 18, 14, 15, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 384 40 [16, 15, 17, 16, 18, 17, 17, 15, 15, 15, 15, 17, 14, 16, 15, 16, 15, 16, 16, 15, 13, 18, 18, 16, 17, 16, 15, 16, 15, 15, 16, 15, 14, 15, 15, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 384 80 [14, 16, 18, 15, 17, 18, 18, 14, 16, 19, 16, 16, 17, 14, 16, 15, 16, 15, 16, 16, 14, 15, 14, 16, 15, 20, 15, 15, 14, 15, 15, 16, 15, 15, 18, 14, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 384 120 [17, 15, 16, 17, 19, 16, 14, 15, 16, 16, 18, 16, 18, 16, 17, 19, 15, 18, 15, 17, 16, 15, 17, 16, 19, 15, 16, 17, 15, 14, 17, 14, 15, 15, 18, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 384 160 [18, 13, 17, 15, 15, 15, 17, 15, 18, 15, 17, 14, 15, 21, 15, 15, 18, 16, 15, 14, 15, 16, 15, 22, 17, 15, 15, 15, 16, 18, 15, 15, 16, 18, 16, 15, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 384 200 [19, 18, 16, 15, 17, 14, 15, 19, 16, 14, 15, 17, 16, 15, 14, 17, 18, 15, 15, 18, 17, 17, 15, 16, 14, 16, 17, 16, 16, 16, 17, 16, 15, 13, 15, 14, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 384 240 [14, 14, 20, 15, 18, 16, 16, 17, 15, 15, 16, 15, 16, 15, 15, 16, 19, 17, 16, 17, 16, 15, 18, 16, 15, 14, 15, 16, 18, 16, 16, 17, 16, 15, 15, 14, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 384 280 [16, 16, 16, 15, 15, 14, 15, 21, 16, 18, 18, 17, 19, 17, 15, 18, 16, 17, 16, 17, 15, 14, 15, 16, 16, 18, 15, 18, 14, 14, 16, 17, 19, 16, 15, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 384 320 [16, 17, 15, 16, 14, 15, 15, 14, 15, 15, 16, 16, 16, 16, 15, 16, 16, 16, 17, 16, 15, 18, 16, 16, 14, 16, 13, 14, 15, 17, 17, 18, 18, 16, 15, 16, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 385
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 384 360 [15, 15, 16, 15, 15, 18, 15, 16, 16, 15, 15, 14, 16, 15, 16, 15, 16, 17, 17, 16, 14, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 385
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 385 0 [19, 15, 16, 16, 16, 16, 17, 15, 17, 14, 15, 17, 15, 15, 15, 15, 16, 17, 14, 13, 15, 15, 17, 15, 16, 14, 16, 14, 15, 15, 19, 15, 14, 15, 15, 15, 15, 19, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 385 40 [17, 15, 17, 16, 15, 14, 16, 17, 16, 16, 16, 14, 15, 17, 15, 16, 17, 15, 16, 16, 22, 14, 15, 16, 17, 16, 16, 18, 14, 15, 16, 15, 16, 15, 15, 18, 14, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 385 80 [15, 15, 18, 15, 16, 16, 15, 15, 15, 16, 16, 16, 17, 16, 15, 14, 16, 15, 15, 15, 15, 16, 16, 14, 17, 17, 15, 15, 14, 15, 18, 18, 15, 17, 17, 17, 18, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 385 120 [19, 16, 15, 14, 17, 17, 16, 17, 15, 17, 16, 14, 15, 16, 17, 16, 17, 17, 16, 15, 16, 15, 18, 16, 16, 15, 18, 14, 17, 15, 16, 16, 17, 15, 16, 15, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 385 160 [17, 16, 17, 15, 14, 16, 14, 15, 15, 16, 18, 15, 16, 15, 15, 17, 16, 17, 16, 21, 15, 15, 16, 17, 16, 15, 17, 17, 16, 16, 16, 15, 15, 15, 15, 18, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 385 200 [17, 17, 14, 17, 14, 17, 18, 15, 16, 17, 17, 15, 16, 13, 15, 16, 17, 14, 16, 14, 16, 18, 15, 16, 18, 14, 17, 18, 14, 16, 15, 16, 16, 14, 16, 15, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 385 240 [15, 16, 16, 15, 17, 16, 16, 15, 19, 16, 17, 16, 17, 15, 15, 16, 17, 17, 18, 15, 15, 16, 17, 15, 15, 16, 15, 16, 16, 16, 15, 16, 15, 15, 16, 14, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 385 280 [15, 15, 16, 15, 16, 15, 15, 14, 17, 15, 15, 15, 16, 17, 15, 15, 15, 16, 16, 14, 16, 15, 18, 15, 15, 14, 17, 18, 15, 17, 16, 17, 16, 15, 14, 16, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 385 320 [15, 15, 17, 15, 14, 16, 15, 16, 15, 15, 15, 16, 15, 16, 17, 15, 15, 14, 14, 16, 16, 14, 16, 16, 16, 15, 14, 13, 14, 16, 15, 16, 17, 15, 16, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 386
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 385 360 [15, 17, 18, 15, 19, 15, 14, 15, 17, 16, 15, 18, 17, 15, 16, 15, 17, 16, 18, 15, 15, 16, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 386
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 386 0 [14, 18, 15, 16, 16, 15, 17, 17, 15, 18, 18, 16, 16, 16, 15, 15, 16, 14, 16, 15, 15, 16, 14, 15, 18, 14, 15, 17, 18, 15, 13, 16, 19, 16, 16, 16, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 386 40 [15, 15, 17, 15, 15, 20, 16, 16, 15, 15, 18, 16, 15, 14, 16, 16, 15, 16, 16, 16, 16, 14, 18, 17, 15, 16, 15, 18, 16, 15, 18, 16, 16, 20, 16, 16, 19, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 386 80 [18, 15, 14, 17, 15, 17, 17, 16, 16, 16, 14, 13, 14, 16, 14, 16, 16, 16, 16, 16, 18, 15, 16, 16, 15, 16, 16, 17, 16, 16, 18, 17, 17, 16, 14, 15, 16, 15, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 386 120 [16, 16, 14, 17, 16, 15, 18, 17, 17, 19, 15, 15, 16, 15, 16, 19, 14, 18, 15, 18, 16, 16, 15, 15, 16, 16, 17, 16, 14, 17, 15, 16, 15, 16, 19, 15, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 386 160 [15, 16, 14, 16, 15, 15, 15, 17, 17, 15, 18, 16, 17, 17, 16, 15, 15, 17, 16, 16, 17, 14, 16, 15, 18, 15, 15, 17, 17, 16, 16, 15, 17, 15, 15, 16, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 386 200 [15, 16, 17, 16, 15, 16, 16, 18, 14, 15, 15, 16, 14, 14, 16, 16, 18, 16, 15, 15, 15, 16, 15, 14, 14, 17, 15, 16, 17, 16, 16, 16, 16, 15, 14, 17, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 386 240 [17, 15, 16, 16, 14, 15, 14, 16, 18, 15, 16, 15, 16, 15, 16, 17, 16, 14, 16, 16, 16, 14, 15, 16, 15, 15, 18, 15, 15, 16, 15, 16, 16, 15, 15, 14, 17, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 386 280 [15, 15, 15, 15, 17, 15, 16, 15, 14, 16, 16, 16, 17, 16, 16, 16, 15, 15, 16, 18, 16, 16, 14, 16, 17, 14, 16, 16, 16, 15, 16, 16, 17, 13, 15, 15, 16, 16, 18, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 386 320 [17, 16, 15, 14, 15, 14, 15, 20, 16, 15, 16, 15, 15, 14, 16, 15, 13, 16, 15, 16, 17, 15, 16, 22, 17, 14, 16, 15, 18, 14, 15, 18, 16, 14, 16, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 387
    · exact chkR_good' (L := 27) gsOK
        (show chkR gs 386 360 [17, 15, 15, 18, 14, 17, 16, 15, 16, 16, 18, 15, 16, 14, 14, 17, 17, 15, 17, 17, 14, 16, 18, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 387
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 387 0 [15, 16, 18, 14, 16, 14, 15, 15, 16, 17, 16, 15, 15, 15, 15, 15, 17, 16, 15, 19, 15, 15, 17, 18, 15, 15, 16, 17, 17, 15, 16, 16, 14, 16, 16, 15, 20, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 387 40 [16, 16, 16, 15, 16, 16, 16, 16, 16, 15, 15, 17, 16, 16, 15, 15, 15, 17, 15, 15, 16, 20, 15, 15, 16, 15, 17, 15, 21, 15, 14, 17, 15, 16, 16, 15, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 387 80 [15, 16, 15, 15, 16, 14, 16, 17, 17, 16, 15, 15, 16, 14, 17, 16, 16, 16, 16, 17, 16, 14, 15, 15, 18, 15, 19, 15, 18, 19, 15, 16, 17, 14, 17, 16, 13, 17, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 387 120 [17, 16, 16, 14, 14, 14, 15, 16, 15, 15, 16, 16, 15, 16, 15, 14, 15, 16, 18, 19, 15, 14, 15, 15, 14, 16, 14, 18, 16, 16, 15, 14, 15, 15, 15, 16, 17, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 387 160 [17, 15, 14, 15, 16, 17, 15, 16, 17, 15, 14, 16, 17, 19, 14, 15, 14, 16, 15, 16, 14, 15, 16, 16, 15, 17, 13, 15, 16, 14, 16, 16, 15, 18, 14, 15, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 387 200 [17, 17, 16, 15, 15, 16, 15, 14, 17, 16, 17, 16, 15, 15, 16, 14, 15, 17, 18, 15, 16, 15, 16, 15, 17, 16, 17, 15, 16, 15, 17, 15, 17, 15, 19, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 387 240 [16, 15, 16, 16, 18, 16, 14, 15, 16, 16, 14, 16, 15, 16, 17, 15, 20, 15, 15, 18, 15, 16, 17, 16, 15, 15, 16, 16, 15, 16, 17, 15, 14, 15, 16, 18, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 387 280 [14, 17, 15, 15, 14, 14, 16, 16, 16, 17, 16, 14, 14, 16, 18, 18, 17, 15, 14, 14, 16, 18, 15, 18, 15, 17, 14, 18, 15, 16, 16, 15, 21, 17, 15, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 387 320 [15, 15, 15, 18, 16, 15, 17, 15, 14, 15, 15, 20, 16, 16, 15, 17, 15, 14, 16, 16, 16, 18, 15, 16, 15, 14, 17, 15, 18, 18, 15, 15, 15, 16, 16, 16, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 388
    · exact chkR_good' (L := 28) gsOK
        (show chkR gs 387 360 [14, 15, 17, 15, 18, 14, 18, 15, 18, 18, 16, 17, 15, 14, 16, 14, 16, 15, 18, 15, 16, 15, 18, 15, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 388
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 388 0 [17, 15, 16, 16, 14, 15, 16, 16, 17, 14, 16, 17, 16, 17, 14, 16, 18, 15, 17, 15, 16, 15, 15, 17, 16, 15, 14, 16, 16, 16, 17, 18, 16, 15, 18, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 388 40 [18, 16, 15, 15, 16, 15, 15, 14, 18, 16, 17, 16, 14, 15, 15, 15, 14, 14, 14, 17, 15, 16, 17, 15, 16, 15, 15, 15, 17, 15, 14, 16, 17, 14, 18, 15, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 388 80 [16, 15, 15, 15, 16, 15, 16, 17, 16, 17, 15, 15, 16, 15, 15, 15, 15, 18, 14, 16, 17, 16, 17, 16, 15, 15, 16, 16, 15, 15, 14, 15, 16, 18, 14, 19, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 388 120 [16, 17, 15, 17, 14, 16, 16, 15, 22, 15, 16, 15, 13, 15, 16, 15, 13, 16, 15, 17, 15, 15, 15, 16, 14, 18, 17, 15, 18, 18, 17, 17, 16, 15, 15, 16, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 388 160 [15, 15, 15, 15, 17, 15, 15, 16, 16, 16, 17, 18, 16, 14, 14, 14, 17, 17, 16, 18, 16, 14, 15, 16, 14, 15, 16, 14, 15, 14, 16, 16, 15, 16, 16, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 388 200 [16, 15, 16, 16, 18, 15, 17, 15, 16, 16, 15, 16, 18, 16, 14, 17, 16, 16, 15, 19, 14, 18, 15, 17, 17, 17, 14, 15, 18, 17, 14, 15, 16, 16, 18, 14, 16, 21, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 388 240 [15, 16, 17, 15, 17, 15, 18, 16, 17, 17, 16, 15, 14, 16, 17, 17, 16, 17, 14, 17, 15, 19, 13, 17, 17, 16, 15, 16, 16, 15, 16, 15, 15, 17, 17, 15, 15, 17, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 388 280 [15, 15, 16, 15, 15, 17, 16, 16, 16, 15, 15, 15, 16, 16, 17, 14, 14, 15, 16, 14, 15, 15, 16, 15, 15, 15, 16, 16, 15, 16, 20, 14, 16, 14, 15, 15, 18, 14, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 388 320 [18, 15, 17, 15, 15, 16, 16, 16, 17, 15, 18, 16, 16, 17, 16, 15, 17, 17, 16, 16, 15, 16, 18, 17, 15, 17, 17, 15, 14, 17, 16, 14, 15, 14, 15, 17, 17, 14, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 389
    · exact chkR_good' (L := 29) gsOK
        (show chkR gs 388 360 [14, 13, 16, 16, 15, 16, 18, 22, 14, 16, 15, 16, 16, 16, 14, 14, 17, 16, 19, 15, 15, 17, 17, 15, 15, 16, 16, 15, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 389
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 389 0 [19, 17, 14, 18, 15, 14, 17, 15, 16, 18, 15, 15, 14, 15, 16, 15, 17, 15, 17, 17, 18, 15, 16, 18, 15, 15, 15, 17, 17, 16, 19, 18, 15, 14, 16, 14, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 389 40 [15, 15, 16, 17, 15, 17, 15, 17, 15, 16, 17, 15, 16, 16, 15, 16, 16, 15, 15, 14, 19, 16, 14, 16, 15, 16, 18, 18, 14, 15, 16, 15, 15, 15, 16, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 389 80 [15, 16, 15, 16, 17, 15, 14, 15, 16, 18, 16, 16, 15, 17, 16, 17, 17, 15, 17, 15, 17, 19, 18, 15, 16, 16, 16, 14, 16, 17, 16, 15, 16, 16, 15, 17, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 389 120 [15, 15, 18, 15, 14, 15, 17, 15, 17, 15, 14, 18, 15, 15, 18, 15, 15, 15, 15, 15, 16, 17, 16, 16, 16, 18, 18, 17, 15, 16, 16, 17, 18, 16, 17, 15, 18, 14, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 389 160 [16, 17, 15, 17, 15, 17, 17, 16, 17, 15, 15, 17, 15, 17, 15, 18, 14, 18, 15, 16, 15, 16, 16, 15, 15, 15, 16, 16, 17, 16, 14, 15, 16, 14, 15, 16, 17, 19, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 389 200 [17, 16, 16, 21, 15, 20, 19, 16, 14, 15, 19, 14, 17, 15, 16, 18, 15, 17, 15, 15, 18, 19, 17, 16, 16, 18, 20, 16, 18, 19, 16, 16, 15, 16, 15, 16, 15, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 389 240 [16, 17, 16, 15, 19, 15, 17, 15, 16, 17, 17, 15, 15, 15, 16, 16, 16, 17, 14, 17, 16, 17, 17, 15, 17, 16, 16, 15, 18, 16, 17, 16, 15, 19, 18, 15, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 389 280 [14, 21, 17, 18, 16, 14, 15, 15, 15, 15, 15, 16, 16, 15, 16, 15, 18, 14, 15, 16, 15, 16, 16, 15, 16, 17, 14, 16, 14, 15, 16, 16, 16, 16, 17, 17, 14, 19, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 389 320 [16, 15, 14, 16, 17, 16, 17, 17, 15, 16, 14, 14, 16, 16, 15, 17, 15, 16, 14, 16, 19, 14, 16, 17, 18, 16, 16, 17, 17, 16, 16, 14, 16, 14, 17, 15, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 390
    · exact chkR_good' (L := 30) gsOK
        (show chkR gs 389 360 [15, 17, 20, 16, 15, 16, 15, 17, 16, 15, 15, 15, 18, 15, 14, 16, 15, 15, 16, 16, 17, 16, 15, 18, 16, 15, 17, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 390
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 390 0 [21, 17, 19, 18, 17, 17, 17, 16, 15, 16, 15, 17, 16, 14, 16, 15, 20, 17, 18, 14, 16, 14, 18, 15, 14, 16, 15, 15, 17, 15, 15, 14, 15, 16, 20, 15, 15, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 390 40 [16, 17, 16, 17, 17, 16, 16, 14, 14, 17, 16, 15, 17, 16, 16, 16, 15, 15, 17, 16, 15, 17, 16, 16, 20, 15, 16, 15, 14, 16, 16, 15, 17, 16, 16, 14, 18, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 390 80 [15, 16, 16, 15, 18, 13, 16, 17, 16, 16, 15, 15, 17, 14, 16, 16, 14, 15, 22, 14, 17, 14, 17, 16, 18, 17, 18, 16, 15, 16, 15, 16, 17, 14, 16, 15, 19, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 390 120 [15, 16, 14, 15, 16, 16, 15, 17, 17, 15, 16, 15, 15, 19, 15, 16, 15, 13, 15, 16, 16, 16, 16, 14, 16, 16, 14, 16, 14, 14, 15, 16, 15, 15, 16, 16, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 390 160 [18, 15, 16, 16, 15, 16, 15, 16, 15, 14, 14, 17, 16, 15, 16, 15, 16, 16, 17, 16, 17, 17, 16, 16, 20, 20, 19, 15, 17, 15, 19, 15, 15, 19, 16, 16, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 390 200 [16, 16, 15, 16, 18, 13, 16, 15, 14, 16, 17, 17, 17, 16, 14, 15, 15, 14, 17, 14, 16, 16, 14, 15, 15, 15, 17, 14, 17, 15, 14, 16, 16, 17, 15, 17, 14, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 390 240 [16, 16, 16, 15, 13, 16, 17, 16, 15, 17, 15, 15, 16, 14, 19, 18, 17, 15, 17, 16, 16, 18, 15, 15, 15, 14, 17, 15, 16, 14, 15, 15, 16, 15, 15, 15, 16, 17, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 390 280 [17, 16, 15, 15, 15, 18, 14, 17, 15, 15, 15, 14, 14, 15, 17, 16, 16, 17, 16, 16, 16, 16, 17, 17, 18, 15, 16, 17, 15, 15, 16, 16, 20, 15, 15, 18, 16, 16, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 390 320 [15, 18, 20, 18, 18, 16, 15, 14, 18, 14, 15, 17, 14, 15, 16, 17, 15, 18, 18, 16, 15, 15, 14, 17, 16, 16, 16, 18, 18, 15, 15, 16, 16, 14, 16, 19, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 391
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 390 360 [16, 16, 15, 16, 15, 17, 15, 16, 17, 17, 14, 18, 15, 14, 15, 17, 17, 18, 16, 16, 15, 16, 16, 17, 15, 15, 20, 15, 21, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 391
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 391 0 [15, 16, 18, 16, 18, 15, 15, 16, 16, 17, 17, 16, 16, 16, 17, 16, 17, 16, 16, 15, 17, 17, 16, 17, 14, 14, 16, 17, 16, 14, 15, 15, 15, 15, 18, 15, 14, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 391 40 [15, 15, 15, 16, 16, 18, 16, 15, 16, 16, 15, 17, 17, 19, 16, 16, 15, 16, 16, 16, 16, 17, 16, 17, 14, 15, 16, 14, 15, 16, 16, 16, 17, 17, 16, 17, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 391 80 [16, 16, 17, 18, 16, 17, 15, 16, 18, 15, 14, 14, 16, 16, 16, 16, 16, 14, 18, 15, 16, 15, 16, 18, 20, 15, 16, 16, 14, 17, 20, 15, 17, 15, 17, 16, 17, 19, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 391 120 [16, 15, 18, 16, 16, 15, 16, 17, 14, 16, 18, 16, 15, 16, 14, 15, 15, 16, 17, 16, 16, 15, 16, 18, 15, 14, 14, 15, 14, 17, 16, 15, 15, 15, 16, 15, 15, 17, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 391 160 [15, 18, 15, 16, 15, 16, 17, 17, 15, 14, 15, 17, 18, 16, 18, 17, 17, 16, 16, 16, 16, 15, 16, 16, 16, 18, 15, 14, 16, 18, 16, 16, 16, 16, 14, 16, 14, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 391 200 [15, 16, 16, 15, 20, 17, 13, 15, 15, 15, 16, 17, 15, 16, 15, 17, 15, 16, 14, 14, 15, 13, 16, 16, 17, 15, 16, 15, 16, 15, 14, 15, 16, 14, 15, 19, 16, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 391 240 [15, 16, 15, 19, 17, 16, 18, 15, 16, 16, 17, 16, 15, 17, 15, 15, 15, 15, 16, 16, 15, 15, 15, 15, 16, 16, 17, 15, 17, 15, 15, 16, 16, 15, 15, 16, 16, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 391 280 [15, 15, 14, 18, 15, 15, 15, 16, 15, 15, 16, 17, 14, 15, 17, 17, 15, 17, 17, 15, 17, 16, 16, 15, 17, 17, 17, 16, 16, 15, 16, 16, 16, 15, 15, 15, 15, 16, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 391 320 [16, 16, 20, 16, 15, 15, 14, 14, 13, 18, 16, 14, 17, 18, 16, 14, 15, 15, 15, 15, 15, 18, 15, 15, 17, 15, 14, 16, 15, 15, 17, 14, 14, 16, 15, 15, 15, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 392
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 391 360 [15, 16, 15, 15, 16, 15, 16, 17, 17, 16, 16, 16, 16, 15, 16, 17, 15, 15, 18, 16, 14, 14, 15, 16, 16, 16, 15, 15, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 392
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 392 0 [15, 17, 16, 19, 16, 17, 17, 15, 15, 15, 16, 16, 15, 17, 15, 15, 15, 17, 16, 19, 16, 14, 18, 15, 15, 19, 17, 17, 17, 16, 15, 16, 17, 18, 16, 15, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 392 40 [17, 15, 16, 15, 15, 16, 18, 16, 15, 15, 17, 16, 15, 15, 15, 18, 15, 16, 16, 15, 17, 14, 16, 17, 15, 16, 16, 15, 15, 18, 17, 16, 16, 16, 14, 17, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 392 80 [16, 14, 16, 15, 16, 18, 14, 13, 16, 15, 20, 14, 14, 18, 16, 17, 13, 16, 15, 15, 17, 15, 17, 15, 18, 14, 16, 15, 15, 16, 17, 17, 16, 18, 16, 16, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 392 120 [19, 16, 17, 17, 15, 16, 16, 16, 19, 16, 15, 16, 19, 18, 15, 16, 18, 14, 16, 16, 16, 15, 15, 17, 16, 17, 15, 17, 13, 17, 17, 15, 15, 16, 15, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 392 160 [15, 18, 16, 19, 15, 15, 16, 15, 16, 15, 15, 16, 16, 17, 16, 15, 15, 16, 14, 15, 14, 15, 16, 18, 16, 16, 16, 17, 15, 18, 14, 15, 15, 17, 16, 15, 18, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 392 200 [15, 18, 15, 17, 17, 16, 14, 16, 16, 14, 15, 15, 18, 14, 14, 18, 15, 15, 14, 13, 14, 15, 15, 16, 14, 15, 16, 16, 17, 14, 16, 15, 16, 16, 16, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 392 240 [16, 15, 16, 16, 15, 15, 16, 16, 20, 18, 15, 17, 17, 15, 16, 17, 15, 16, 16, 18, 16, 15, 15, 20, 16, 15, 15, 16, 16, 14, 13, 18, 17, 17, 16, 15, 15, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 392 280 [14, 16, 15, 15, 16, 14, 18, 15, 16, 14, 17, 15, 16, 15, 20, 16, 17, 16, 16, 18, 15, 15, 15, 17, 17, 16, 16, 17, 15, 16, 16, 18, 14, 14, 15, 16, 19, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 392 320 [16, 16, 15, 15, 16, 15, 15, 14, 17, 18, 15, 14, 17, 17, 16, 13, 15, 15, 17, 17, 18, 16, 16, 15, 16, 15, 14, 17, 14, 16, 16, 16, 16, 17, 15, 14, 19, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 393
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 392 360 [15, 18, 16, 14, 15, 16, 15, 16, 15, 13, 16, 15, 16, 17, 17, 15, 17, 16, 14, 16, 15, 17, 15, 16, 15, 16, 14, 19, 15, 17, 18, 16, 21] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 393
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 393 0 [21, 17, 15, 17, 14, 18, 15, 15, 15, 15, 17, 16, 15, 16, 14, 16, 14, 16, 17, 15, 16, 16, 18, 18, 16, 15, 15, 15, 17, 16, 15, 16, 16, 15, 15, 19, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 393 40 [16, 22, 15, 15, 16, 16, 18, 15, 15, 15, 15, 16, 15, 15, 14, 16, 15, 16, 16, 13, 17, 16, 15, 14, 15, 14, 16, 15, 16, 15, 13, 15, 16, 15, 16, 15, 14, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 393 80 [20, 16, 15, 16, 17, 16, 16, 18, 16, 17, 15, 18, 17, 15, 16, 14, 14, 19, 16, 17, 17, 16, 14, 14, 15, 17, 16, 16, 14, 18, 15, 15, 18, 14, 16, 17, 18, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 393 120 [15, 15, 16, 16, 15, 14, 18, 17, 16, 16, 15, 15, 16, 18, 16, 16, 14, 15, 14, 16, 16, 15, 18, 16, 19, 17, 17, 15, 16, 16, 17, 15, 15, 15, 19, 16, 15, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 393 160 [16, 18, 16, 14, 15, 14, 19, 16, 17, 16, 16, 14, 15, 20, 17, 15, 16, 16, 18, 18, 14, 14, 15, 14, 16, 15, 15, 16, 17, 16, 15, 15, 15, 15, 18, 18, 18, 17, 15, 24] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 393 200 [18, 14, 14, 15, 17, 16, 15, 18, 15, 16, 15, 16, 18, 15, 16, 17, 15, 14, 16, 16, 16, 17, 17, 17, 18, 14, 16, 16, 15, 15, 17, 17, 16, 16, 16, 14, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 393 240 [16, 15, 16, 14, 14, 17, 15, 16, 15, 16, 17, 15, 15, 15, 15, 17, 15, 18, 16, 15, 15, 17, 14, 16, 15, 16, 19, 16, 15, 15, 16, 14, 16, 17, 17, 17, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 393 280 [14, 16, 16, 15, 17, 15, 16, 16, 16, 15, 16, 18, 15, 15, 17, 19, 18, 14, 18, 17, 16, 15, 14, 16, 15, 15, 16, 14, 14, 14, 16, 15, 16, 14, 15, 15, 14, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 393 320 [18, 14, 17, 19, 16, 15, 18, 21, 16, 16, 16, 16, 16, 17, 18, 16, 19, 15, 21, 15, 16, 15, 16, 15, 19, 16, 15, 15, 16, 17, 15, 15, 19, 16, 16, 16, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 394
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 393 360 [16, 17, 15, 16, 15, 16, 15, 17, 15, 14, 17, 16, 16, 16, 14, 14, 15, 15, 16, 15, 17, 15, 16, 16, 15, 16, 15, 17, 17, 16, 15, 15, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 394
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 394 0 [21, 17, 16, 16, 16, 17, 16, 15, 13, 15, 15, 17, 18, 15, 16, 16, 15, 15, 16, 16, 16, 19, 17, 14, 15, 16, 18, 16, 16, 15, 18, 15, 17, 17, 15, 19, 16, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 394 40 [15, 15, 16, 15, 16, 15, 15, 14, 14, 16, 16, 17, 17, 15, 16, 16, 15, 14, 14, 16, 16, 18, 15, 15, 16, 14, 16, 16, 18, 16, 16, 15, 15, 16, 14, 14, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 394 80 [15, 16, 14, 15, 14, 17, 15, 17, 18, 16, 15, 15, 15, 16, 16, 16, 18, 17, 16, 16, 14, 17, 15, 15, 16, 14, 16, 17, 15, 14, 20, 18, 16, 16, 15, 17, 17, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 394 120 [15, 17, 16, 15, 17, 16, 15, 14, 18, 17, 15, 16, 16, 18, 17, 14, 15, 15, 15, 17, 17, 15, 16, 15, 17, 14, 16, 19, 17, 15, 16, 16, 15, 16, 17, 16, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 394 160 [15, 16, 16, 17, 16, 17, 15, 15, 15, 16, 15, 17, 15, 15, 15, 16, 14, 15, 18, 14, 17, 16, 15, 15, 15, 14, 15, 14, 15, 16, 15, 18, 15, 15, 16, 16, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 394 200 [17, 17, 15, 16, 16, 15, 16, 16, 15, 15, 16, 18, 15, 15, 15, 18, 16, 17, 15, 18, 16, 15, 16, 16, 18, 15, 20, 15, 16, 16, 14, 15, 18, 16, 15, 16, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 394 240 [14, 16, 14, 15, 15, 18, 18, 16, 15, 17, 16, 15, 18, 19, 15, 15, 17, 16, 14, 15, 15, 17, 19, 14, 16, 17, 16, 15, 16, 17, 16, 17, 17, 15, 17, 15, 17, 19, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 394 280 [15, 17, 16, 18, 21, 15, 15, 17, 19, 16, 17, 15, 15, 19, 16, 15, 15, 15, 15, 15, 16, 14, 15, 15, 15, 16, 17, 14, 16, 15, 15, 18, 15, 16, 14, 15, 15, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 394 320 [17, 16, 15, 16, 16, 18, 16, 16, 15, 17, 15, 16, 17, 17, 17, 18, 16, 16, 18, 17, 16, 14, 16, 16, 16, 17, 17, 16, 15, 15, 16, 16, 17, 16, 16, 15, 15, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 395
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 394 360 [17, 15, 18, 16, 16, 15, 16, 17, 14, 15, 16, 14, 17, 16, 14, 14, 15, 16, 18, 15, 18, 15, 15, 15, 17, 15, 16, 15, 15, 16, 17, 15, 17, 15, 25] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
