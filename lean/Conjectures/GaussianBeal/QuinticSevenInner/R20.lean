import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL20 : List Nat := [406, 407, 408, 409, 410, 411, 412, 413, 414, 415]

set_option maxHeartbeats 0 in
theorem rowsOK20 : ∀ t ∈ rowsL20, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 406
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 406 0 [17, 18, 16, 15, 15, 15, 15, 14, 19, 16, 17, 17, 16, 16, 15, 18, 16, 15, 16, 17, 15, 14, 17, 17, 15, 16, 18, 15, 15, 17, 14, 14, 15, 17, 19, 16, 19, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 406 40 [15, 15, 18, 14, 16, 17, 15, 16, 15, 15, 16, 16, 16, 18, 17, 13, 20, 18, 15, 15, 15, 16, 16, 16, 15, 17, 15, 15, 13, 15, 15, 16, 14, 16, 15, 16, 17, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 406 80 [16, 15, 16, 15, 17, 15, 18, 15, 17, 17, 14, 15, 16, 15, 15, 15, 18, 16, 15, 16, 16, 14, 19, 15, 17, 16, 15, 16, 16, 14, 18, 16, 18, 16, 17, 15, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 406 120 [15, 15, 18, 15, 16, 13, 17, 16, 14, 17, 16, 18, 16, 16, 17, 15, 15, 15, 16, 16, 15, 16, 16, 16, 16, 18, 15, 16, 18, 15, 16, 15, 16, 15, 16, 17, 15, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 406 160 [18, 16, 17, 16, 15, 16, 17, 17, 16, 15, 17, 16, 18, 17, 17, 16, 14, 16, 15, 15, 15, 15, 17, 16, 15, 15, 19, 16, 18, 17, 15, 15, 17, 16, 16, 17, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 406 200 [14, 16, 14, 15, 16, 17, 15, 17, 15, 16, 15, 17, 16, 15, 17, 13, 16, 17, 16, 16, 14, 15, 16, 15, 15, 15, 18, 17, 15, 14, 14, 15, 15, 14, 17, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 406 240 [16, 14, 16, 19, 16, 15, 16, 15, 18, 17, 16, 15, 15, 15, 15, 17, 15, 14, 17, 17, 16, 16, 16, 15, 16, 17, 16, 17, 18, 14, 18, 17, 19, 18, 16, 17, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 406 280 [15, 15, 17, 14, 15, 14, 16, 16, 16, 15, 17, 16, 16, 15, 14, 17, 16, 18, 19, 14, 17, 16, 16, 16, 16, 16, 16, 17, 14, 16, 15, 14, 16, 21, 15, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 406 320 [15, 15, 16, 18, 15, 17, 16, 16, 17, 16, 15, 15, 16, 17, 13, 16, 15, 17, 14, 18, 16, 17, 15, 17, 18, 15, 15, 14, 17, 15, 16, 17, 16, 16, 17, 15, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 406 360 [22, 14, 15, 16, 15, 15, 18, 16, 15, 15, 15, 15, 13, 14, 14, 14, 16, 15, 15, 15, 16, 17, 16, 16, 14, 14, 14, 15, 18, 15, 16, 16, 16, 18, 16, 15, 15, 15, 24, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 407
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 406 400 [16, 15, 20, 16, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 407
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 407 0 [18, 16, 16, 16, 18, 14, 15, 15, 19, 17, 16, 17, 14, 15, 16, 16, 15, 14, 16, 16, 15, 14, 16, 15, 17, 15, 15, 17, 15, 14, 16, 14, 15, 15, 16, 15, 13, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 407 40 [16, 14, 16, 18, 16, 20, 17, 16, 16, 17, 15, 21, 14, 16, 17, 17, 17, 16, 16, 14, 18, 15, 15, 15, 16, 14, 16, 16, 15, 18, 16, 15, 19, 16, 15, 15, 14, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 407 80 [14, 15, 16, 17, 16, 16, 17, 16, 15, 15, 15, 14, 14, 14, 15, 17, 17, 15, 17, 15, 17, 16, 14, 15, 14, 16, 16, 16, 14, 15, 15, 17, 15, 16, 15, 16, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 407 120 [15, 15, 15, 16, 16, 16, 16, 16, 15, 17, 20, 17, 14, 17, 15, 15, 15, 15, 16, 14, 15, 15, 16, 17, 16, 17, 17, 15, 15, 16, 16, 16, 15, 13, 15, 19, 15, 14, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 407 160 [16, 16, 16, 15, 15, 15, 15, 19, 16, 17, 14, 16, 15, 16, 15, 15, 17, 17, 17, 15, 15, 16, 16, 14, 18, 15, 18, 15, 15, 16, 16, 17, 16, 16, 15, 14, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 407 200 [14, 15, 17, 15, 15, 16, 15, 15, 14, 17, 16, 15, 17, 16, 15, 15, 16, 14, 18, 15, 15, 15, 15, 16, 14, 18, 18, 14, 16, 17, 16, 19, 17, 16, 17, 15, 15, 17, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 407 240 [16, 16, 14, 18, 15, 16, 17, 15, 20, 15, 16, 16, 14, 16, 15, 15, 16, 15, 18, 17, 16, 15, 15, 16, 14, 15, 16, 14, 16, 17, 16, 14, 16, 14, 14, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 407 280 [15, 15, 20, 16, 16, 15, 16, 15, 15, 17, 15, 16, 15, 17, 17, 16, 17, 14, 17, 17, 17, 17, 15, 18, 16, 17, 17, 16, 18, 15, 15, 16, 16, 16, 18, 15, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 407 320 [15, 15, 14, 14, 15, 18, 17, 15, 17, 18, 20, 16, 14, 15, 15, 13, 15, 15, 15, 15, 16, 14, 16, 16, 15, 16, 14, 16, 14, 15, 16, 17, 16, 18, 15, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 407 360 [17, 16, 16, 16, 14, 17, 16, 17, 17, 15, 16, 15, 15, 16, 15, 16, 18, 15, 15, 14, 18, 16, 16, 16, 16, 16, 17, 15, 15, 16, 16, 14, 15, 16, 15, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 408
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 407 400 [15, 18, 14, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 408
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 408 0 [15, 17, 15, 17, 16, 15, 15, 16, 15, 14, 16, 15, 17, 15, 16, 16, 14, 16, 17, 14, 15, 16, 15, 16, 14, 14, 15, 17, 14, 18, 16, 14, 14, 14, 16, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 408 40 [14, 16, 16, 15, 18, 15, 15, 18, 16, 15, 15, 15, 14, 18, 14, 17, 17, 17, 16, 15, 18, 15, 16, 17, 19, 17, 18, 15, 15, 16, 15, 16, 15, 18, 17, 16, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 408 80 [16, 15, 17, 16, 15, 15, 15, 17, 16, 15, 15, 17, 17, 15, 14, 14, 18, 18, 19, 15, 16, 16, 16, 15, 15, 18, 14, 15, 17, 16, 16, 15, 16, 15, 15, 19, 15, 15, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 408 120 [17, 14, 14, 16, 15, 17, 17, 16, 15, 15, 15, 15, 15, 15, 17, 15, 14, 16, 16, 16, 15, 14, 15, 16, 16, 16, 15, 14, 15, 16, 14, 17, 18, 15, 17, 15, 15, 17, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 408 160 [14, 17, 15, 16, 16, 16, 17, 14, 14, 16, 15, 15, 16, 16, 16, 18, 16, 16, 16, 15, 17, 17, 16, 15, 15, 16, 17, 15, 17, 15, 16, 16, 15, 15, 15, 17, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 408 200 [16, 14, 14, 16, 15, 15, 16, 15, 15, 16, 16, 15, 15, 17, 17, 16, 14, 17, 16, 17, 15, 16, 17, 16, 15, 14, 18, 16, 15, 15, 18, 17, 16, 16, 16, 16, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 408 240 [16, 20, 16, 15, 15, 16, 15, 18, 15, 18, 17, 17, 16, 15, 18, 16, 17, 14, 16, 15, 15, 17, 15, 18, 17, 16, 16, 16, 17, 16, 15, 15, 15, 16, 15, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 408 280 [16, 16, 14, 18, 17, 17, 16, 15, 15, 15, 16, 19, 16, 18, 16, 16, 15, 17, 15, 17, 15, 16, 17, 17, 17, 14, 15, 17, 17, 16, 16, 15, 15, 17, 16, 16, 16, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 408 320 [15, 15, 16, 15, 14, 14, 15, 16, 15, 15, 16, 15, 14, 14, 15, 15, 16, 16, 14, 15, 15, 16, 17, 16, 14, 22, 17, 14, 16, 16, 17, 16, 15, 15, 16, 16, 15, 19, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 408 360 [18, 18, 17, 16, 16, 16, 16, 15, 15, 15, 18, 17, 19, 16, 14, 17, 15, 19, 15, 18, 15, 15, 14, 17, 14, 14, 16, 15, 15, 18, 17, 16, 16, 17, 16, 16, 15, 15, 21, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 409
    · exact chkR_good' (L := 9) gsOK
        (show chkR gs 408 400 [15, 16, 16, 15, 18, 16, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 409
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 409 0 [18, 15, 16, 17, 16, 16, 18, 16, 15, 15, 15, 15, 16, 17, 17, 16, 17, 15, 16, 17, 17, 16, 15, 16, 16, 15, 15, 18, 17, 16, 16, 17, 15, 15, 14, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 409 40 [17, 14, 19, 14, 14, 15, 15, 15, 16, 15, 15, 17, 16, 15, 16, 16, 15, 16, 15, 14, 15, 17, 16, 16, 16, 14, 14, 17, 15, 15, 15, 16, 16, 19, 17, 17, 20, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 409 80 [16, 17, 16, 18, 18, 17, 16, 15, 19, 17, 15, 15, 14, 16, 16, 19, 18, 15, 17, 16, 15, 16, 15, 14, 16, 17, 16, 18, 14, 18, 16, 14, 18, 15, 14, 16, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 409 120 [15, 15, 17, 18, 15, 15, 15, 16, 18, 15, 16, 14, 16, 15, 16, 15, 16, 15, 16, 15, 15, 16, 17, 16, 16, 20, 17, 15, 15, 15, 20, 15, 15, 15, 16, 16, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 409 160 [17, 15, 17, 16, 16, 17, 15, 16, 17, 15, 16, 15, 15, 15, 17, 18, 14, 16, 16, 16, 16, 16, 17, 17, 16, 17, 17, 15, 15, 19, 18, 16, 16, 16, 17, 17, 16, 14, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 409 200 [18, 16, 15, 15, 17, 15, 15, 18, 15, 19, 14, 15, 16, 15, 15, 15, 15, 14, 14, 15, 19, 16, 14, 16, 16, 15, 15, 17, 18, 16, 15, 15, 19, 17, 18, 15, 15, 16, 21, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 409 240 [15, 15, 16, 17, 16, 17, 15, 15, 15, 16, 16, 15, 15, 15, 15, 15, 16, 15, 15, 15, 16, 16, 17, 17, 16, 16, 15, 16, 17, 16, 15, 16, 15, 17, 16, 14, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 409 280 [17, 18, 17, 16, 14, 16, 14, 17, 15, 16, 15, 17, 16, 15, 17, 15, 16, 15, 14, 17, 16, 17, 17, 16, 14, 16, 14, 16, 15, 17, 15, 18, 15, 15, 16, 17, 15, 15, 21, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 409 320 [19, 16, 16, 16, 14, 14, 16, 14, 16, 17, 14, 14, 14, 16, 14, 16, 16, 16, 16, 14, 15, 16, 15, 17, 15, 16, 14, 15, 16, 14, 16, 16, 18, 17, 16, 17, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 409 360 [18, 17, 17, 15, 15, 15, 17, 14, 18, 17, 16, 14, 16, 14, 17, 14, 16, 16, 18, 18, 15, 17, 16, 17, 16, 15, 15, 17, 16, 17, 16, 17, 17, 14, 15, 15, 15, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 410
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 409 400 [15, 17, 17, 16, 17, 16, 15, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 410
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 410 0 [18, 15, 16, 14, 15, 15, 16, 18, 16, 16, 15, 16, 17, 15, 14, 15, 16, 16, 19, 19, 15, 17, 16, 18, 18, 17, 15, 16, 20, 19, 15, 15, 16, 20, 16, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 410 40 [16, 13, 17, 19, 17, 16, 13, 15, 15, 16, 16, 15, 18, 17, 15, 16, 18, 17, 16, 15, 16, 17, 15, 18, 15, 14, 17, 15, 15, 14, 16, 17, 16, 16, 15, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 410 80 [17, 16, 16, 16, 16, 15, 15, 16, 18, 16, 16, 14, 14, 18, 16, 18, 15, 22, 15, 15, 18, 17, 14, 16, 16, 16, 16, 15, 19, 17, 15, 17, 15, 16, 14, 18, 15, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 410 120 [16, 15, 15, 15, 17, 17, 17, 15, 17, 16, 14, 15, 15, 15, 14, 15, 16, 14, 15, 19, 17, 17, 14, 16, 17, 15, 14, 16, 15, 17, 15, 16, 15, 16, 15, 15, 17, 15, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 410 160 [14, 15, 17, 13, 18, 16, 17, 14, 17, 17, 15, 18, 16, 18, 16, 17, 16, 18, 17, 14, 17, 18, 16, 19, 16, 15, 16, 15, 16, 15, 16, 15, 15, 17, 18, 14, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 410 200 [17, 17, 15, 14, 19, 15, 15, 15, 16, 17, 18, 16, 16, 15, 14, 18, 14, 16, 18, 16, 14, 16, 16, 17, 16, 17, 16, 15, 15, 15, 18, 16, 15, 17, 18, 17, 14, 15, 20, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 410 240 [15, 13, 14, 15, 14, 16, 15, 16, 15, 15, 14, 17, 15, 15, 15, 17, 14, 17, 16, 17, 17, 17, 17, 16, 16, 17, 15, 14, 16, 16, 15, 16, 15, 16, 18, 16, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 410 280 [16, 15, 16, 16, 17, 17, 19, 17, 17, 16, 15, 15, 17, 13, 15, 14, 16, 16, 19, 15, 17, 15, 14, 15, 15, 16, 17, 16, 14, 15, 17, 16, 16, 16, 16, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 410 320 [16, 16, 18, 17, 18, 19, 16, 15, 15, 17, 16, 15, 18, 17, 18, 16, 15, 17, 15, 16, 17, 15, 17, 17, 15, 16, 15, 16, 16, 17, 14, 16, 16, 17, 14, 14, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 410 360 [17, 16, 16, 16, 14, 16, 15, 16, 16, 15, 15, 15, 16, 16, 15, 16, 15, 16, 16, 16, 15, 14, 15, 17, 16, 17, 15, 15, 17, 16, 21, 17, 15, 16, 15, 20, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 411
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 410 400 [16, 16, 17, 18, 15, 16, 15, 16, 17, 16, 23] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 411
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 411 0 [14, 13, 15, 15, 14, 14, 17, 18, 18, 15, 16, 16, 14, 15, 14, 17, 17, 14, 16, 15, 16, 17, 15, 15, 18, 19, 15, 15, 18, 17, 16, 17, 16, 14, 14, 15, 15, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 411 40 [15, 16, 15, 17, 16, 16, 17, 15, 15, 14, 15, 15, 16, 15, 16, 15, 14, 19, 14, 15, 16, 17, 18, 15, 14, 15, 16, 16, 15, 15, 14, 16, 16, 16, 18, 17, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 411 80 [14, 18, 18, 15, 18, 16, 16, 15, 20, 15, 17, 16, 15, 16, 15, 17, 16, 15, 18, 16, 17, 16, 15, 15, 15, 14, 17, 16, 15, 15, 16, 16, 17, 16, 17, 16, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 411 120 [16, 16, 16, 16, 16, 15, 18, 14, 16, 15, 18, 15, 16, 16, 14, 16, 14, 15, 16, 17, 15, 14, 16, 16, 15, 19, 15, 16, 15, 18, 17, 18, 17, 17, 17, 16, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 411 160 [17, 16, 16, 16, 16, 15, 15, 17, 16, 17, 14, 15, 16, 15, 16, 16, 16, 15, 16, 17, 16, 17, 14, 13, 14, 14, 14, 16, 15, 16, 17, 16, 15, 15, 16, 13, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 411 200 [14, 15, 16, 15, 16, 16, 15, 15, 16, 14, 15, 15, 16, 16, 15, 15, 17, 14, 17, 17, 15, 15, 17, 17, 16, 17, 15, 16, 17, 15, 14, 14, 14, 17, 15, 14, 17, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 411 240 [15, 16, 16, 14, 15, 16, 15, 16, 17, 16, 18, 16, 15, 17, 16, 17, 14, 14, 15, 16, 18, 14, 18, 15, 16, 19, 16, 16, 15, 15, 17, 16, 15, 17, 14, 16, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 411 280 [16, 15, 15, 17, 16, 15, 15, 17, 15, 16, 16, 16, 14, 14, 14, 17, 14, 16, 16, 15, 16, 19, 16, 17, 16, 16, 15, 15, 15, 16, 15, 14, 17, 15, 16, 15, 18, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 411 320 [14, 15, 17, 16, 20, 15, 16, 16, 15, 15, 17, 16, 16, 15, 16, 17, 17, 17, 20, 16, 16, 18, 20, 17, 15, 15, 16, 14, 16, 16, 15, 15, 17, 15, 16, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 411 360 [17, 17, 17, 16, 17, 16, 14, 14, 15, 16, 16, 17, 16, 14, 16, 15, 15, 15, 15, 14, 15, 16, 16, 15, 16, 19, 15, 18, 19, 16, 15, 15, 16, 16, 16, 16, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 412
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 411 400 [14, 15, 16, 17, 16, 15, 16, 16, 14, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 412
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 412 0 [18, 14, 14, 15, 19, 16, 15, 17, 15, 16, 17, 15, 15, 15, 16, 16, 15, 16, 15, 15, 18, 16, 17, 17, 14, 16, 15, 17, 17, 17, 16, 15, 14, 16, 14, 16, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 412 40 [15, 18, 15, 16, 18, 15, 19, 15, 16, 15, 16, 15, 15, 15, 16, 16, 15, 17, 17, 18, 17, 18, 15, 16, 18, 17, 19, 15, 17, 16, 17, 17, 16, 16, 16, 19, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 412 80 [16, 17, 15, 16, 14, 14, 17, 15, 17, 15, 17, 17, 15, 16, 15, 15, 15, 16, 15, 15, 16, 15, 17, 14, 16, 14, 16, 15, 15, 17, 17, 18, 15, 16, 17, 16, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 412 120 [14, 16, 17, 15, 15, 17, 17, 15, 15, 17, 14, 14, 14, 17, 16, 15, 15, 17, 16, 15, 16, 17, 16, 16, 16, 16, 17, 15, 17, 15, 17, 17, 17, 17, 19, 16, 16, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 412 160 [14, 15, 16, 15, 15, 17, 16, 16, 17, 15, 16, 16, 15, 16, 18, 14, 14, 17, 17, 15, 16, 15, 14, 24, 14, 14, 16, 17, 16, 15, 17, 18, 15, 16, 15, 15, 16, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 412 200 [15, 16, 15, 17, 16, 16, 16, 14, 15, 14, 19, 15, 14, 15, 16, 15, 16, 17, 16, 17, 15, 16, 16, 15, 15, 14, 15, 14, 17, 15, 16, 20, 17, 15, 17, 17, 15, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 412 240 [16, 16, 13, 15, 15, 16, 13, 16, 16, 19, 16, 22, 15, 15, 15, 15, 16, 17, 17, 18, 15, 16, 16, 15, 16, 16, 16, 15, 15, 17, 15, 16, 15, 15, 17, 14, 14, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 412 280 [15, 16, 17, 16, 16, 16, 16, 16, 16, 15, 21, 16, 16, 17, 15, 16, 15, 14, 16, 14, 17, 16, 17, 17, 15, 15, 16, 16, 17, 15, 18, 16, 17, 16, 16, 15, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 412 320 [16, 16, 15, 16, 16, 17, 16, 17, 15, 16, 15, 14, 15, 16, 16, 16, 17, 15, 15, 16, 14, 14, 16, 16, 15, 16, 18, 14, 17, 18, 15, 16, 16, 16, 15, 16, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 412 360 [15, 16, 15, 16, 17, 16, 16, 17, 15, 20, 15, 15, 14, 18, 15, 15, 15, 17, 16, 16, 14, 15, 15, 19, 17, 14, 15, 17, 15, 16, 17, 14, 17, 16, 17, 16, 17, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 413
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 412 400 [15, 16, 18, 16, 14, 16, 17, 14, 14, 19, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 413
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 413 0 [15, 16, 16, 15, 15, 16, 14, 17, 16, 16, 14, 15, 15, 14, 16, 15, 16, 16, 17, 14, 16, 17, 14, 16, 14, 15, 16, 15, 15, 16, 15, 16, 17, 14, 18, 15, 14, 15, 19, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 413 40 [14, 19, 16, 15, 17, 15, 16, 17, 17, 15, 17, 16, 15, 16, 15, 15, 15, 17, 18, 18, 17, 16, 18, 16, 21, 15, 15, 15, 16, 17, 15, 15, 17, 15, 15, 18, 17, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 413 80 [16, 16, 18, 14, 17, 14, 17, 15, 17, 15, 15, 16, 15, 16, 15, 16, 18, 15, 15, 16, 14, 15, 15, 15, 15, 15, 16, 15, 17, 14, 16, 16, 17, 15, 16, 19, 18, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 413 120 [15, 15, 16, 16, 15, 17, 17, 15, 16, 16, 19, 16, 16, 17, 14, 15, 18, 15, 16, 15, 17, 16, 16, 15, 16, 15, 15, 15, 18, 15, 16, 15, 15, 16, 16, 15, 15, 20, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 413 160 [14, 16, 16, 18, 16, 15, 17, 15, 17, 18, 14, 16, 17, 15, 16, 17, 16, 17, 17, 16, 18, 15, 17, 15, 16, 16, 17, 17, 15, 15, 15, 15, 17, 14, 16, 15, 17, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 413 200 [17, 17, 16, 15, 16, 15, 15, 18, 15, 17, 16, 15, 18, 15, 15, 17, 15, 16, 15, 15, 15, 15, 15, 15, 16, 15, 17, 16, 15, 15, 18, 14, 14, 18, 15, 17, 14, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 413 240 [16, 14, 15, 17, 18, 20, 17, 21, 18, 15, 15, 17, 16, 17, 15, 18, 18, 14, 15, 16, 16, 16, 16, 16, 14, 15, 17, 15, 15, 16, 15, 16, 16, 15, 15, 15, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 413 280 [14, 17, 15, 14, 18, 15, 19, 14, 17, 14, 17, 16, 14, 14, 17, 16, 17, 17, 18, 18, 17, 16, 15, 15, 18, 16, 16, 16, 15, 16, 16, 15, 17, 18, 17, 18, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 413 320 [17, 16, 18, 15, 17, 15, 16, 16, 17, 15, 14, 16, 15, 17, 16, 15, 15, 17, 15, 17, 15, 15, 15, 18, 15, 16, 16, 15, 15, 16, 15, 16, 17, 16, 16, 16, 15, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 413 360 [16, 15, 18, 17, 15, 19, 18, 16, 17, 15, 15, 16, 16, 17, 15, 16, 16, 18, 16, 14, 17, 16, 16, 16, 14, 16, 16, 16, 17, 15, 16, 13, 15, 15, 15, 16, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 414
    · exact chkR_good' (L := 14) gsOK
        (show chkR gs 413 400 [17, 15, 14, 16, 18, 15, 16, 16, 17, 16, 16, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 414
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 414 0 [17, 16, 18, 15, 15, 15, 16, 16, 16, 17, 17, 15, 17, 14, 14, 14, 15, 18, 15, 16, 15, 16, 16, 15, 16, 15, 16, 15, 16, 16, 15, 21, 18, 19, 15, 14, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 414 40 [17, 14, 15, 15, 18, 15, 14, 17, 17, 16, 14, 19, 16, 15, 16, 15, 14, 15, 15, 17, 15, 16, 15, 16, 16, 15, 14, 16, 16, 17, 17, 16, 17, 16, 18, 15, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 414 80 [18, 14, 17, 18, 16, 14, 15, 15, 16, 16, 16, 14, 15, 17, 16, 16, 17, 14, 14, 16, 16, 16, 17, 17, 15, 15, 16, 17, 15, 15, 15, 15, 15, 16, 15, 16, 15, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 154
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 414 120 [15, 17, 16, 15, 17, 17, 17, 15, 15, 16, 17, 16, 17, 15, 17, 16, 13, 17, 17, 19, 20, 17, 17, 15, 18, 14, 15, 16, 17, 16, 14, 19, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h154 : y < 155
    · obtain rfl : y = 154 := by omega
      exact good_of_flags (n := 17) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h155 : y < 195
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 414 155 [16, 16, 15, 17, 14, 16, 16, 15, 15, 15, 17, 16, 18, 16, 17, 15, 16, 15, 15, 15, 16, 16, 15, 16, 15, 15, 16, 16, 16, 18, 17, 15, 16, 15, 18, 15, 16, 17, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h195 : y < 235
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 414 195 [17, 15, 16, 17, 17, 15, 16, 14, 15, 16, 16, 14, 15, 15, 15, 16, 16, 15, 15, 15, 18, 14, 16, 15, 15, 15, 15, 16, 16, 15, 18, 15, 16, 14, 14, 15, 14, 16, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h235 : y < 275
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 414 235 [15, 18, 16, 17, 15, 17, 15, 16, 17, 18, 16, 14, 17, 15, 14, 15, 17, 15, 17, 20, 22, 15, 15, 16, 15, 15, 15, 15, 15, 16, 16, 19, 16, 14, 17, 16, 14, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h275 : y < 315
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 414 275 [16, 15, 14, 16, 14, 20, 16, 15, 15, 16, 15, 15, 15, 16, 14, 15, 14, 17, 17, 18, 16, 16, 16, 17, 16, 16, 15, 16, 16, 17, 17, 15, 17, 16, 15, 15, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h315 : y < 355
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 414 315 [16, 16, 17, 15, 16, 16, 14, 15, 16, 16, 14, 14, 15, 18, 16, 17, 16, 16, 14, 16, 16, 16, 15, 13, 16, 16, 16, 14, 16, 17, 16, 15, 15, 16, 16, 18, 15, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h355 : y < 395
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 414 355 [15, 15, 16, 15, 17, 16, 15, 15, 16, 15, 19, 17, 15, 17, 16, 14, 14, 16, 17, 17, 18, 17, 14, 15, 18, 15, 18, 14, 14, 16, 16, 15, 15, 16, 14, 16, 16, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h395 : y < 415
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 414 395 [15, 16, 16, 17, 13, 16, 17, 17, 16, 16, 16, 15, 14, 15, 17, 16, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 415
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 415 0 [17, 16, 15, 16, 15, 16, 13, 14, 16, 16, 15, 15, 16, 16, 15, 16, 15, 14, 15, 16, 16, 15, 15, 16, 15, 17, 23, 15, 17, 16, 17, 16, 14, 17, 16, 16, 16, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 415 40 [18, 19, 16, 16, 20, 17, 16, 14, 15, 15, 18, 18, 15, 15, 16, 18, 15, 15, 16, 14, 15, 15, 15, 18, 16, 15, 16, 15, 15, 15, 16, 16, 16, 15, 15, 14, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 415 80 [15, 15, 16, 16, 17, 15, 16, 16, 14, 18, 14, 19, 16, 15, 15, 14, 16, 14, 16, 15, 17, 16, 15, 16, 15, 14, 15, 16, 15, 16, 15, 18, 14, 16, 15, 16, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 415 120 [16, 18, 16, 15, 18, 16, 15, 15, 14, 16, 17, 15, 15, 17, 15, 18, 15, 15, 14, 15, 17, 17, 15, 15, 15, 17, 15, 16, 16, 17, 17, 14, 18, 15, 16, 15, 14, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 415 160 [19, 15, 16, 17, 15, 15, 14, 17, 16, 15, 17, 16, 15, 17, 17, 19, 15, 15, 16, 15, 15, 14, 15, 17, 15, 16, 14, 15, 15, 14, 15, 17, 15, 16, 15, 15, 18, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 234
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 415 200 [15, 16, 15, 16, 15, 15, 15, 15, 17, 15, 15, 17, 16, 16, 16, 14, 17, 15, 15, 16, 15, 18, 16, 16, 17, 14, 16, 15, 17, 17, 17, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h234 : y < 235
    · obtain rfl : y = 234 := by omega
      exact good_of_flags (n := 18) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h235 : y < 275
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 415 235 [15, 19, 16, 14, 18, 16, 17, 17, 16, 15, 15, 16, 15, 14, 15, 15, 15, 16, 14, 16, 16, 18, 16, 14, 15, 15, 15, 15, 17, 18, 16, 16, 16, 16, 15, 16, 14, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h275 : y < 315
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 415 275 [17, 15, 16, 16, 16, 15, 16, 18, 15, 15, 14, 17, 15, 14, 15, 15, 15, 15, 15, 16, 18, 14, 16, 18, 15, 16, 17, 15, 15, 15, 14, 15, 15, 16, 15, 15, 14, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h315 : y < 355
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 415 315 [17, 18, 15, 16, 18, 15, 14, 15, 16, 17, 15, 15, 16, 16, 16, 15, 14, 15, 20, 15, 17, 16, 14, 15, 15, 14, 15, 15, 17, 18, 15, 17, 17, 14, 14, 15, 17, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h355 : y < 395
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 415 355 [15, 14, 15, 16, 16, 16, 14, 15, 15, 17, 16, 14, 14, 14, 15, 19, 17, 15, 16, 16, 16, 16, 18, 16, 16, 15, 17, 14, 16, 15, 17, 15, 19, 15, 17, 17, 19, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h395 : y < 416
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 415 395 [16, 17, 16, 17, 16, 14, 14, 17, 19, 16, 15, 17, 14, 16, 14, 15, 16, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
