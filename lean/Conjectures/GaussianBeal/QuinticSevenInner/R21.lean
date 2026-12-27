import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL21 : List Nat := [416, 417, 418, 419, 420, 421, 422, 423, 424, 425]

set_option maxHeartbeats 0 in
theorem rowsOK21 : ∀ t ∈ rowsL21, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 416
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 416 0 [17, 17, 15, 14, 15, 18, 14, 15, 17, 15, 17, 16, 16, 15, 16, 16, 17, 15, 14, 16, 19, 15, 16, 15, 18, 14, 16, 15, 18, 16, 16, 16, 16, 16, 20, 16, 14, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 416 40 [15, 16, 18, 16, 16, 16, 16, 16, 16, 18, 14, 20, 16, 14, 17, 13, 14, 16, 16, 16, 16, 15, 16, 15, 15, 19, 16, 14, 16, 15, 17, 16, 14, 14, 15, 16, 18, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 416 80 [16, 15, 14, 17, 16, 16, 14, 15, 15, 15, 17, 15, 16, 15, 15, 16, 15, 14, 17, 15, 16, 19, 16, 19, 16, 15, 17, 15, 18, 15, 16, 15, 17, 14, 15, 15, 15, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 416 120 [14, 15, 16, 15, 17, 16, 17, 17, 16, 14, 15, 14, 16, 15, 18, 15, 16, 15, 15, 16, 17, 15, 17, 15, 18, 15, 17, 15, 17, 15, 15, 15, 16, 18, 17, 17, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 416 160 [18, 18, 15, 15, 17, 15, 15, 15, 15, 17, 15, 16, 15, 15, 15, 17, 14, 17, 15, 15, 16, 18, 18, 15, 16, 16, 15, 16, 15, 14, 17, 15, 16, 17, 15, 15, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 416 200 [15, 16, 16, 18, 15, 18, 16, 16, 17, 16, 16, 16, 17, 16, 15, 15, 17, 16, 17, 16, 15, 15, 15, 15, 16, 16, 16, 15, 15, 17, 17, 16, 16, 16, 18, 15, 14, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 416 240 [16, 14, 15, 16, 15, 16, 16, 15, 18, 14, 16, 15, 17, 14, 17, 18, 15, 14, 16, 15, 15, 17, 14, 16, 15, 16, 15, 17, 15, 16, 18, 15, 16, 17, 17, 19, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 416 280 [15, 16, 16, 17, 17, 18, 15, 13, 17, 16, 14, 17, 16, 15, 15, 16, 18, 14, 14, 15, 16, 16, 16, 19, 15, 15, 15, 21, 15, 16, 17, 14, 15, 16, 15, 16, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 416 320 [14, 15, 20, 16, 17, 14, 16, 16, 14, 19, 16, 15, 15, 16, 19, 16, 17, 16, 17, 16, 15, 16, 16, 15, 17, 17, 15, 17, 16, 14, 18, 16, 15, 17, 16, 15, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 376
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 416 360 [13, 14, 17, 15, 14, 15, 15, 16, 16, 15, 14, 15, 15, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h376 : y < 377
    · obtain rfl : y = 376 := by omega
      exact good_of_flags (n := 15) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h377 : y < 417
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 416 377 [16, 16, 15, 16, 17, 15, 14, 14, 14, 16, 16, 16, 15, 16, 15, 17, 16, 17, 15, 17, 16, 16, 17, 15, 16, 14, 17, 20, 16, 15, 21, 16, 14, 15, 15, 15, 20, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 417
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 417 0 [17, 15, 16, 16, 16, 15, 17, 16, 16, 17, 17, 16, 16, 18, 19, 15, 16, 16, 17, 16, 15, 15, 20, 15, 18, 16, 17, 18, 14, 17, 16, 20, 15, 15, 16, 16, 14, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 417 40 [15, 16, 14, 15, 16, 14, 17, 15, 17, 17, 15, 17, 15, 19, 16, 16, 14, 14, 16, 16, 15, 13, 15, 16, 17, 14, 13, 16, 16, 16, 16, 15, 16, 15, 15, 16, 15, 14, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 417 80 [16, 14, 16, 15, 15, 18, 16, 16, 17, 17, 16, 17, 16, 15, 20, 19, 16, 14, 16, 18, 16, 15, 17, 15, 16, 18, 15, 16, 15, 16, 15, 15, 16, 16, 17, 13, 15, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 417 120 [16, 15, 16, 16, 15, 17, 15, 17, 15, 16, 14, 18, 15, 15, 17, 15, 17, 16, 15, 16, 17, 16, 16, 15, 16, 16, 16, 18, 15, 17, 15, 17, 15, 15, 17, 16, 18, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 417 160 [15, 15, 18, 20, 16, 15, 18, 15, 16, 19, 15, 17, 14, 15, 15, 14, 15, 15, 15, 15, 17, 15, 20, 15, 15, 16, 16, 14, 15, 15, 15, 14, 16, 15, 16, 16, 20, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 417 200 [16, 16, 16, 15, 18, 17, 15, 18, 16, 15, 16, 16, 16, 16, 15, 15, 15, 15, 16, 15, 16, 16, 15, 16, 16, 16, 16, 16, 16, 19, 16, 15, 16, 16, 15, 16, 16, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 417 240 [16, 15, 15, 15, 16, 17, 15, 16, 16, 17, 16, 15, 15, 15, 17, 16, 14, 17, 14, 15, 15, 14, 15, 14, 15, 16, 14, 14, 16, 17, 14, 16, 17, 15, 16, 16, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 417 280 [15, 16, 15, 18, 15, 16, 15, 15, 17, 15, 16, 15, 16, 16, 17, 15, 15, 15, 15, 17, 15, 15, 17, 15, 15, 16, 15, 16, 16, 16, 15, 15, 14, 15, 15, 16, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 417 320 [15, 15, 16, 16, 15, 16, 18, 14, 17, 17, 20, 16, 16, 15, 15, 18, 17, 15, 15, 16, 17, 15, 15, 15, 15, 18, 15, 15, 16, 17, 14, 16, 15, 15, 17, 16, 15, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 417 360 [15, 14, 17, 17, 16, 14, 16, 16, 16, 16, 17, 15, 16, 15, 16, 17, 19, 15, 15, 15, 16, 16, 17, 15, 16, 15, 16, 17, 17, 16, 15, 18, 19, 16, 15, 14, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 418
    · exact chkR_good' (L := 18) gsOK
        (show chkR gs 417 400 [15, 15, 15, 14, 15, 17, 17, 16, 16, 16, 14, 15, 15, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 418
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 418 0 [16, 15, 19, 14, 14, 14, 15, 15, 16, 18, 21, 16, 17, 16, 16, 15, 15, 16, 15, 16, 18, 15, 18, 19, 14, 16, 16, 15, 14, 17, 15, 14, 15, 20, 14, 15, 17, 17, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 418 40 [15, 16, 17, 15, 16, 15, 16, 15, 16, 16, 15, 17, 15, 15, 16, 15, 16, 14, 17, 17, 16, 17, 16, 18, 14, 15, 17, 16, 16, 19, 16, 16, 15, 15, 15, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 418 80 [16, 15, 17, 15, 14, 15, 15, 16, 15, 14, 16, 16, 16, 15, 17, 16, 18, 15, 14, 17, 14, 16, 15, 14, 16, 16, 18, 18, 19, 17, 15, 14, 16, 17, 17, 15, 17, 21, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 418 120 [16, 16, 19, 15, 19, 14, 14, 15, 14, 15, 15, 15, 18, 14, 17, 17, 18, 15, 15, 18, 14, 15, 17, 15, 15, 17, 15, 17, 17, 14, 17, 15, 15, 17, 16, 15, 17, 16, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 418 160 [18, 16, 15, 17, 14, 14, 16, 15, 14, 16, 18, 18, 16, 16, 17, 18, 15, 15, 18, 16, 15, 15, 15, 19, 16, 16, 14, 17, 15, 15, 14, 18, 17, 15, 15, 15, 14, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 418 200 [16, 16, 16, 17, 16, 14, 16, 16, 17, 16, 17, 15, 16, 15, 16, 15, 15, 15, 17, 19, 14, 18, 15, 15, 16, 14, 15, 15, 14, 15, 17, 17, 17, 16, 16, 16, 16, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 418 240 [15, 19, 15, 16, 17, 16, 17, 15, 15, 16, 16, 17, 17, 18, 18, 15, 16, 17, 17, 16, 16, 15, 14, 17, 15, 14, 14, 15, 14, 18, 16, 15, 15, 15, 15, 16, 18, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 418 280 [19, 16, 16, 14, 15, 18, 20, 15, 17, 15, 15, 15, 16, 14, 15, 16, 19, 17, 16, 16, 15, 16, 14, 18, 16, 16, 16, 18, 17, 15, 15, 17, 15, 16, 16, 15, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 418 320 [16, 15, 16, 15, 19, 18, 20, 14, 16, 15, 20, 15, 14, 16, 17, 18, 13, 15, 14, 16, 15, 17, 15, 17, 14, 15, 15, 16, 16, 15, 16, 16, 15, 15, 15, 15, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 418 360 [15, 15, 18, 13, 21, 16, 19, 15, 18, 13, 15, 16, 15, 18, 15, 17, 18, 14, 14, 15, 17, 16, 14, 16, 15, 16, 17, 15, 16, 18, 16, 16, 14, 14, 18, 18, 16, 14, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 419
    · exact chkR_good' (L := 19) gsOK
        (show chkR gs 418 400 [14, 17, 20, 15, 17, 16, 15, 18, 15, 14, 15, 15, 19, 17, 16, 15, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 419
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 419 0 [15, 18, 19, 15, 16, 17, 16, 15, 15, 18, 15, 15, 15, 16, 15, 16, 15, 17, 15, 15, 19, 17, 16, 16, 17, 16, 16, 14, 16, 15, 16, 17, 14, 14, 14, 18, 15, 20, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 419 40 [17, 16, 16, 15, 15, 18, 14, 17, 18, 16, 15, 15, 17, 15, 17, 16, 16, 20, 16, 18, 14, 16, 14, 16, 16, 16, 17, 17, 16, 15, 22, 15, 15, 16, 16, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 419 80 [18, 16, 16, 15, 15, 14, 19, 15, 15, 18, 16, 15, 15, 15, 15, 14, 16, 16, 14, 16, 17, 16, 17, 20, 15, 15, 17, 17, 16, 18, 16, 15, 16, 15, 16, 15, 17, 16, 17, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 419 120 [18, 15, 17, 17, 16, 15, 16, 15, 18, 14, 16, 15, 15, 15, 16, 17, 14, 17, 15, 15, 17, 15, 15, 17, 15, 14, 15, 16, 15, 15, 15, 16, 17, 18, 15, 14, 15, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 419 160 [14, 16, 16, 15, 16, 14, 14, 16, 16, 18, 15, 17, 14, 16, 18, 13, 16, 18, 17, 19, 17, 18, 16, 17, 15, 15, 16, 15, 15, 16, 16, 16, 18, 17, 16, 18, 16, 17, 21, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 419 200 [15, 14, 16, 16, 15, 15, 14, 15, 15, 15, 14, 14, 15, 16, 18, 14, 16, 15, 17, 16, 15, 16, 16, 15, 16, 19, 17, 17, 16, 17, 16, 16, 18, 18, 15, 18, 18, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 419 240 [16, 14, 15, 16, 15, 16, 16, 18, 15, 18, 19, 17, 15, 16, 16, 20, 16, 17, 16, 15, 17, 17, 16, 16, 16, 15, 15, 15, 16, 18, 18, 16, 15, 15, 15, 14, 14, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 419 280 [17, 16, 17, 16, 17, 15, 14, 15, 15, 17, 14, 16, 17, 15, 16, 17, 16, 15, 17, 16, 16, 17, 16, 17, 15, 14, 18, 16, 15, 18, 17, 15, 14, 15, 16, 15, 15, 18, 19, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 419 320 [15, 15, 15, 16, 16, 15, 14, 15, 15, 17, 16, 16, 15, 15, 15, 16, 15, 14, 16, 14, 16, 15, 15, 14, 16, 17, 15, 15, 16, 16, 15, 17, 16, 17, 19, 15, 15, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 419 360 [17, 14, 15, 17, 20, 16, 16, 18, 16, 16, 17, 16, 16, 15, 18, 17, 15, 16, 17, 15, 16, 16, 15, 17, 17, 16, 15, 16, 14, 15, 14, 18, 17, 15, 14, 14, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 420
    · exact chkR_good' (L := 20) gsOK
        (show chkR gs 419 400 [15, 16, 17, 16, 14, 14, 16, 16, 15, 15, 18, 14, 16, 15, 15, 16, 16, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 420
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 420 0 [16, 15, 17, 21, 18, 17, 15, 17, 15, 15, 14, 16, 19, 15, 15, 18, 16, 17, 15, 16, 17, 14, 16, 15, 15, 15, 15, 16, 17, 14, 15, 16, 14, 18, 17, 17, 17, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 420 40 [14, 16, 15, 17, 15, 16, 15, 16, 16, 20, 15, 14, 15, 15, 16, 16, 16, 15, 15, 17, 15, 14, 15, 17, 19, 18, 16, 15, 16, 15, 17, 16, 15, 15, 17, 16, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 420 80 [15, 18, 16, 21, 15, 15, 16, 16, 15, 15, 17, 16, 17, 16, 15, 16, 15, 15, 16, 15, 15, 16, 16, 15, 16, 17, 16, 18, 16, 17, 15, 14, 15, 17, 15, 18, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 420 120 [16, 16, 13, 17, 16, 15, 15, 17, 16, 15, 18, 15, 18, 15, 15, 20, 15, 16, 16, 17, 15, 18, 18, 15, 18, 15, 16, 17, 14, 17, 15, 18, 16, 19, 15, 16, 16, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 420 160 [16, 16, 14, 19, 17, 17, 14, 16, 16, 17, 15, 15, 15, 15, 15, 18, 15, 20, 17, 14, 19, 16, 15, 15, 18, 16, 16, 14, 16, 14, 16, 13, 15, 19, 20, 16, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 420 200 [15, 14, 17, 14, 15, 15, 14, 20, 16, 17, 15, 14, 15, 16, 16, 14, 15, 15, 17, 15, 16, 13, 18, 15, 17, 15, 15, 15, 16, 17, 16, 15, 16, 16, 15, 16, 17, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 420 240 [15, 15, 17, 17, 15, 17, 16, 16, 16, 18, 15, 15, 15, 15, 15, 15, 17, 15, 17, 14, 15, 16, 17, 15, 16, 14, 15, 24, 16, 17, 15, 16, 15, 15, 16, 15, 18, 13, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 420 280 [16, 17, 17, 14, 17, 15, 15, 17, 17, 15, 15, 16, 17, 14, 15, 15, 18, 16, 17, 17, 17, 15, 16, 19, 16, 15, 15, 16, 16, 16, 16, 17, 16, 15, 15, 15, 17, 15, 20, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 420 320 [16, 15, 16, 16, 15, 15, 15, 15, 15, 15, 16, 14, 18, 15, 15, 17, 16, 16, 14, 17, 16, 15, 18, 14, 15, 14, 16, 15, 16, 15, 20, 18, 17, 16, 16, 15, 15, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 420 360 [16, 17, 17, 16, 16, 15, 14, 17, 16, 15, 15, 16, 15, 17, 17, 14, 16, 15, 17, 16, 16, 15, 15, 16, 16, 17, 16, 15, 15, 14, 16, 19, 14, 15, 15, 18, 18, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 421
    · exact chkR_good' (L := 21) gsOK
        (show chkR gs 420 400 [16, 14, 15, 17, 15, 17, 14, 17, 16, 15, 17, 17, 15, 16, 16, 15, 16, 14, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 421
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 421 0 [15, 15, 14, 15, 15, 15, 19, 16, 15, 18, 15, 14, 14, 15, 17, 14, 17, 16, 17, 17, 18, 14, 18, 16, 14, 16, 18, 18, 21, 16, 17, 16, 15, 16, 17, 17, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 421 40 [16, 16, 15, 16, 17, 16, 15, 16, 18, 13, 17, 16, 17, 18, 16, 14, 15, 15, 16, 14, 15, 16, 15, 14, 16, 16, 16, 15, 14, 16, 17, 15, 15, 13, 15, 16, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 421 80 [18, 15, 15, 17, 16, 15, 16, 16, 15, 15, 16, 15, 15, 16, 15, 16, 18, 16, 14, 17, 17, 14, 17, 16, 18, 15, 16, 16, 17, 15, 13, 15, 16, 16, 17, 18, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 421 120 [17, 16, 14, 14, 15, 16, 18, 15, 16, 17, 19, 15, 15, 15, 16, 15, 15, 17, 16, 16, 17, 19, 16, 16, 17, 15, 16, 15, 18, 15, 15, 16, 16, 15, 15, 16, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 421 160 [20, 14, 14, 16, 16, 16, 17, 16, 16, 16, 15, 15, 17, 16, 15, 15, 15, 15, 15, 18, 16, 17, 14, 14, 17, 16, 16, 15, 15, 15, 15, 17, 15, 16, 14, 15, 15, 14, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 421 200 [14, 16, 15, 16, 16, 15, 17, 17, 17, 17, 17, 17, 15, 15, 15, 16, 19, 16, 17, 17, 15, 17, 14, 14, 17, 14, 18, 16, 16, 16, 16, 19, 13, 17, 17, 17, 15, 14, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 421 240 [17, 17, 17, 17, 15, 15, 15, 16, 15, 15, 15, 16, 16, 15, 15, 15, 14, 16, 15, 14, 18, 14, 16, 15, 16, 14, 17, 17, 16, 15, 16, 16, 15, 15, 19, 15, 15, 18, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 421 280 [16, 15, 18, 16, 15, 18, 16, 16, 16, 14, 16, 16, 20, 16, 15, 15, 16, 16, 16, 15, 15, 20, 16, 14, 13, 19, 16, 15, 16, 16, 15, 14, 15, 16, 15, 16, 14, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 421 320 [15, 18, 15, 18, 16, 20, 14, 14, 16, 16, 15, 16, 17, 16, 15, 16, 17, 14, 16, 15, 15, 17, 17, 16, 16, 17, 16, 17, 16, 16, 16, 15, 16, 16, 15, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 421 360 [16, 14, 15, 15, 18, 14, 15, 16, 15, 15, 17, 18, 16, 18, 15, 16, 15, 14, 17, 16, 15, 16, 15, 15, 16, 16, 20, 14, 13, 15, 16, 16, 16, 17, 15, 15, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 422
    · exact chkR_good' (L := 22) gsOK
        (show chkR gs 421 400 [18, 18, 17, 17, 18, 14, 16, 16, 16, 17, 15, 15, 15, 16, 16, 18, 14, 18, 16, 15, 19, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 422
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 422 0 [17, 15, 15, 16, 16, 17, 14, 16, 17, 16, 14, 18, 17, 17, 15, 20, 14, 15, 14, 16, 15, 16, 14, 16, 16, 15, 16, 15, 16, 15, 16, 15, 15, 15, 19, 14, 16, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 422 40 [16, 16, 17, 14, 18, 14, 16, 18, 15, 14, 16, 14, 15, 16, 16, 15, 18, 15, 16, 16, 17, 16, 15, 17, 16, 16, 15, 17, 17, 17, 16, 16, 16, 16, 14, 17, 16, 15, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 422 80 [15, 16, 16, 16, 16, 16, 18, 18, 16, 14, 19, 17, 17, 16, 15, 16, 16, 15, 17, 15, 15, 17, 17, 18, 14, 16, 15, 16, 15, 15, 17, 16, 15, 17, 16, 15, 18, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 422 120 [15, 15, 15, 14, 15, 18, 15, 16, 14, 15, 18, 18, 17, 15, 15, 19, 14, 16, 14, 18, 16, 15, 18, 17, 14, 16, 18, 17, 16, 16, 14, 16, 15, 17, 15, 14, 16, 14, 21, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 422 160 [15, 16, 17, 15, 17, 15, 16, 15, 18, 17, 15, 17, 15, 13, 15, 17, 15, 16, 14, 21, 18, 17, 19, 15, 14, 16, 17, 15, 14, 15, 16, 15, 18, 14, 16, 15, 14, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 422 200 [16, 15, 17, 18, 18, 15, 15, 16, 15, 17, 17, 15, 17, 15, 17, 19, 14, 16, 17, 16, 16, 15, 16, 15, 18, 16, 15, 16, 15, 17, 16, 13, 15, 14, 17, 16, 20, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 422 240 [16, 16, 17, 14, 15, 14, 14, 17, 16, 15, 15, 16, 14, 16, 14, 15, 15, 15, 15, 16, 15, 17, 16, 17, 17, 16, 14, 16, 17, 15, 15, 16, 15, 16, 16, 18, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 422 280 [15, 17, 17, 14, 14, 17, 18, 15, 15, 16, 17, 18, 14, 17, 16, 13, 16, 15, 16, 15, 18, 17, 18, 14, 17, 15, 15, 14, 18, 16, 14, 15, 18, 17, 17, 15, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 422 320 [16, 16, 16, 15, 17, 17, 15, 15, 15, 16, 16, 15, 15, 15, 16, 16, 17, 16, 15, 17, 15, 15, 16, 17, 16, 17, 16, 18, 16, 15, 15, 19, 16, 14, 17, 14, 19, 18, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 422 360 [17, 15, 16, 17, 16, 16, 16, 15, 15, 17, 14, 16, 15, 16, 15, 16, 14, 15, 17, 14, 14, 16, 15, 15, 15, 18, 17, 16, 14, 15, 17, 15, 16, 16, 15, 15, 16, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 423
    · exact chkR_good' (L := 23) gsOK
        (show chkR gs 422 400 [16, 18, 16, 18, 15, 16, 19, 16, 16, 14, 14, 15, 16, 15, 14, 17, 17, 14, 16, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 423
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 423 0 [17, 16, 16, 15, 18, 15, 16, 14, 16, 16, 14, 18, 15, 15, 23, 17, 15, 16, 16, 16, 17, 15, 18, 17, 15, 14, 17, 16, 15, 15, 16, 17, 15, 14, 15, 17, 14, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 423 40 [17, 15, 17, 15, 15, 15, 16, 18, 16, 15, 14, 16, 15, 16, 18, 16, 15, 16, 17, 17, 15, 15, 16, 16, 17, 15, 15, 17, 16, 18, 14, 15, 15, 17, 15, 18, 19, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 423 80 [16, 18, 15, 18, 16, 14, 16, 16, 15, 15, 15, 17, 18, 17, 15, 15, 17, 16, 15, 15, 15, 15, 15, 18, 15, 16, 15, 15, 15, 15, 17, 16, 17, 17, 16, 16, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 423 120 [15, 17, 16, 15, 15, 15, 15, 17, 17, 16, 16, 15, 15, 16, 19, 16, 17, 16, 16, 16, 16, 18, 15, 16, 16, 16, 15, 14, 17, 16, 17, 15, 16, 16, 16, 14, 17, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 423 160 [16, 15, 15, 15, 15, 16, 17, 15, 16, 16, 15, 19, 16, 14, 14, 19, 15, 17, 15, 18, 17, 16, 16, 16, 16, 16, 16, 15, 17, 16, 16, 19, 16, 14, 19, 17, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 423 200 [16, 15, 16, 16, 15, 18, 15, 15, 15, 17, 14, 15, 15, 20, 19, 17, 14, 15, 16, 14, 14, 17, 17, 16, 15, 17, 17, 14, 16, 17, 19, 16, 16, 16, 17, 14, 16, 13, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 423 240 [21, 17, 17, 18, 14, 15, 16, 15, 16, 14, 16, 16, 18, 18, 15, 15, 15, 15, 17, 16, 14, 15, 16, 15, 18, 19, 17, 18, 13, 16, 18, 16, 14, 16, 15, 15, 16, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 423 280 [15, 16, 16, 15, 17, 15, 17, 14, 14, 16, 16, 17, 19, 17, 15, 16, 16, 16, 14, 15, 15, 16, 14, 16, 14, 16, 15, 17, 15, 17, 16, 15, 15, 20, 16, 16, 16, 16, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 423 320 [16, 15, 15, 15, 16, 16, 16, 16, 16, 14, 15, 16, 14, 15, 16, 15, 16, 15, 16, 16, 17, 15, 15, 15, 16, 15, 15, 16, 15, 17, 17, 14, 17, 20, 16, 15, 14, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 423 360 [16, 17, 19, 16, 16, 16, 15, 17, 15, 14, 17, 16, 16, 14, 20, 15, 17, 15, 16, 14, 16, 17, 15, 17, 19, 16, 16, 16, 14, 15, 15, 16, 15, 15, 14, 16, 17, 19, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 424
    · exact chkR_good' (L := 24) gsOK
        (show chkR gs 423 400 [16, 15, 15, 14, 15, 17, 14, 16, 15, 16, 14, 16, 18, 15, 16, 16, 15, 16, 15, 21, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 424
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 424 0 [15, 16, 15, 17, 16, 16, 14, 15, 16, 15, 15, 15, 15, 15, 17, 16, 22, 17, 15, 19, 15, 15, 18, 15, 16, 15, 16, 14, 17, 16, 18, 15, 15, 17, 14, 16, 16, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 424 40 [13, 19, 17, 17, 15, 15, 18, 16, 15, 15, 15, 17, 15, 15, 16, 16, 16, 15, 16, 19, 16, 18, 14, 15, 21, 14, 16, 15, 16, 16, 18, 17, 16, 14, 15, 16, 21, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 424 80 [16, 16, 13, 15, 17, 15, 16, 14, 14, 15, 17, 16, 15, 17, 18, 15, 15, 14, 15, 15, 15, 14, 15, 17, 18, 15, 15, 17, 17, 15, 16, 14, 16, 18, 16, 17, 19, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 424 120 [16, 16, 16, 15, 15, 16, 16, 16, 15, 14, 15, 15, 19, 18, 15, 17, 16, 15, 14, 16, 16, 16, 15, 14, 14, 16, 15, 17, 17, 13, 15, 17, 17, 15, 15, 16, 15, 14, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 424 160 [17, 16, 13, 15, 18, 15, 18, 15, 16, 16, 15, 16, 15, 16, 15, 16, 14, 16, 17, 16, 18, 16, 17, 15, 19, 16, 18, 15, 16, 15, 16, 16, 14, 18, 15, 15, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 424 200 [15, 16, 15, 16, 14, 14, 14, 14, 16, 16, 17, 16, 15, 16, 17, 16, 15, 18, 15, 15, 18, 15, 17, 15, 17, 17, 14, 15, 14, 20, 15, 16, 16, 15, 18, 14, 16, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 424 240 [14, 18, 14, 15, 17, 16, 16, 17, 16, 14, 16, 14, 15, 16, 16, 15, 14, 15, 16, 19, 15, 14, 17, 17, 15, 14, 14, 16, 15, 18, 16, 16, 15, 16, 16, 16, 14, 18, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 424 280 [17, 18, 15, 15, 15, 18, 15, 18, 16, 17, 17, 15, 16, 14, 17, 16, 15, 16, 18, 16, 15, 16, 16, 18, 16, 17, 16, 16, 16, 17, 15, 16, 16, 15, 15, 17, 16, 14, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 424 320 [18, 15, 15, 18, 16, 17, 14, 16, 17, 17, 15, 16, 14, 19, 14, 16, 16, 16, 14, 17, 15, 15, 17, 15, 17, 14, 16, 16, 16, 14, 15, 16, 15, 16, 15, 15, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 424 360 [14, 18, 16, 17, 16, 15, 16, 16, 17, 17, 17, 18, 14, 16, 15, 15, 18, 16, 16, 15, 16, 16, 15, 16, 17, 17, 16, 14, 14, 15, 15, 15, 15, 16, 16, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 425
    · exact chkR_good' (L := 25) gsOK
        (show chkR gs 424 400 [15, 14, 15, 16, 16, 17, 17, 16, 16, 17, 15, 14, 16, 15, 15, 16, 17, 15, 20, 17, 16, 14, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 425
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 425 0 [15, 20, 15, 16, 16, 15, 14, 18, 18, 18, 15, 18, 14, 16, 16, 15, 16, 16, 18, 17, 18, 16, 15, 15, 15, 17, 18, 16, 14, 15, 16, 16, 15, 15, 18, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 425 40 [15, 15, 16, 15, 15, 18, 16, 18, 16, 16, 20, 16, 16, 20, 15, 15, 16, 16, 16, 14, 16, 16, 16, 15, 15, 17, 14, 15, 15, 18, 17, 14, 15, 15, 15, 16, 15, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 425 80 [15, 15, 16, 14, 14, 20, 16, 18, 14, 14, 16, 16, 14, 14, 14, 14, 16, 20, 15, 16, 17, 16, 16, 15, 16, 15, 15, 14, 15, 15, 16, 17, 17, 17, 16, 18, 18, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 425 120 [17, 17, 15, 15, 14, 17, 16, 16, 14, 17, 18, 18, 15, 16, 15, 16, 15, 14, 17, 17, 17, 16, 15, 16, 16, 15, 17, 17, 14, 17, 15, 15, 16, 15, 15, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 425 160 [15, 16, 16, 16, 16, 19, 16, 15, 18, 16, 17, 16, 17, 16, 19, 17, 17, 16, 15, 15, 16, 16, 19, 16, 17, 15, 15, 17, 16, 16, 15, 15, 16, 16, 16, 15, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 425 200 [19, 17, 15, 20, 15, 15, 15, 16, 16, 15, 16, 16, 13, 16, 15, 15, 14, 14, 15, 17, 15, 13, 18, 15, 15, 15, 16, 16, 19, 15, 15, 16, 16, 17, 16, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 425 240 [16, 15, 19, 15, 15, 16, 15, 16, 16, 16, 16, 17, 17, 18, 15, 15, 16, 14, 15, 14, 16, 15, 15, 15, 14, 16, 15, 13, 16, 15, 14, 14, 17, 15, 16, 15, 14, 16, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 425 280 [17, 16, 19, 14, 19, 16, 17, 17, 16, 16, 14, 16, 15, 15, 16, 15, 18, 19, 15, 15, 16, 15, 24, 15, 17, 17, 18, 16, 16, 16, 16, 15, 15, 15, 15, 16, 16, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 425 320 [17, 16, 15, 14, 15, 16, 14, 16, 16, 15, 16, 17, 14, 15, 14, 16, 17, 13, 14, 16, 20, 15, 15, 15, 15, 15, 14, 14, 18, 15, 14, 14, 16, 16, 14, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 425 360 [18, 17, 16, 16, 14, 16, 18, 18, 15, 15, 15, 17, 14, 16, 16, 16, 16, 16, 15, 16, 15, 14, 17, 16, 17, 14, 14, 16, 16, 14, 16, 17, 16, 16, 15, 14, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 426
    · exact chkR_good' (L := 26) gsOK
        (show chkR gs 425 400 [16, 16, 16, 16, 15, 15, 15, 15, 15, 18, 16, 18, 14, 15, 16, 15, 15, 17, 18, 14, 15, 17, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
