import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL15 : List Nat := [350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361]

set_option maxHeartbeats 0 in
theorem rowsOK15 : ∀ t ∈ rowsL15, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 350
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 350 0 [15, 15, 16, 15, 15, 14, 16, 16, 15, 15, 15, 18, 15, 15, 15, 15, 17, 15, 16, 15, 17, 16, 18, 15, 15, 16, 15, 15, 16, 16, 15, 15, 17, 18, 14, 17, 16, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 350 40 [16, 15, 14, 19, 17, 17, 14, 15, 15, 16, 14, 16, 17, 15, 15, 16, 16, 16, 14, 16, 15, 16, 15, 19, 17, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 350 80 [15, 15, 16, 18, 19, 17, 18, 15, 15, 15, 19, 14, 15, 18, 16, 14, 16, 16, 18, 15, 17, 16, 19, 14, 16, 16, 19, 14, 14, 18, 16, 16, 19, 16, 16, 17, 16, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 350 120 [16, 15, 14, 14, 15, 16, 16, 16, 15, 16, 16, 14, 16, 15, 17, 14, 15, 16, 15, 15, 15, 16, 18, 16, 15, 16, 16, 17, 14, 17, 15, 16, 17, 14, 16, 15, 14, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 350 160 [14, 16, 15, 15, 14, 16, 14, 16, 15, 15, 18, 15, 16, 15, 15, 17, 15, 15, 17, 14, 17, 17, 16, 15, 16, 15, 16, 14, 17, 16, 14, 15, 15, 17, 16, 15, 14, 15, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 350 200 [16, 17, 16, 17, 16, 17, 15, 17, 16, 18, 15, 17, 18, 14, 17, 16, 21, 15, 15, 15, 17, 17, 19, 15, 15, 14, 15, 16, 17, 18, 15, 15, 15, 15, 16, 15, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 350 240 [16, 14, 16, 16, 13, 17, 15, 16, 15, 15, 17, 17, 15, 15, 15, 16, 15, 14, 16, 15, 18, 14, 15, 15, 16, 16, 17, 16, 17, 15, 15, 15, 16, 16, 16, 15, 17, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 350 280 [16, 17, 16, 17, 16, 15, 15, 20, 16, 18, 14, 15, 14, 14, 14, 16, 15, 15, 15, 15, 14, 17, 15, 17, 14, 16, 16, 15, 16, 15, 16, 16, 17, 16, 15, 15, 16, 19, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 351
    · exact chkR_good' (L := 31) gsOK
        (show chkR gs 350 320 [16, 16, 15, 15, 16, 16, 18, 18, 15, 18, 17, 19, 15, 15, 18, 17, 16, 15, 15, 15, 15, 16, 16, 15, 16, 18, 17, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 351
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 351 0 [19, 15, 14, 15, 17, 16, 15, 15, 16, 15, 14, 16, 18, 16, 16, 17, 16, 16, 18, 17, 16, 18, 15, 14, 16, 15, 15, 15, 16, 15, 16, 17, 15, 18, 15, 14, 16, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 351 40 [15, 15, 17, 17, 16, 17, 16, 16, 19, 15, 15, 15, 17, 15, 15, 15, 17, 16, 17, 14, 16, 15, 14, 14, 21, 15, 15, 16, 16, 15, 18, 17, 17, 17, 16, 15, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 351 80 [16, 17, 16, 16, 17, 14, 15, 15, 16, 16, 15, 15, 15, 14, 16, 16, 15, 18, 19, 14, 14, 18, 16, 16, 16, 17, 16, 17, 15, 15, 15, 15, 18, 17, 16, 15, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 351 120 [17, 15, 15, 16, 15, 19, 18, 18, 17, 15, 14, 15, 17, 15, 15, 15, 15, 16, 15, 16, 19, 16, 15, 16, 17, 15, 15, 17, 17, 18, 16, 16, 14, 16, 14, 17, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 351 160 [15, 17, 17, 15, 15, 17, 16, 15, 16, 16, 16, 15, 14, 15, 15, 15, 16, 17, 17, 17, 15, 14, 14, 17, 15, 14, 16, 15, 18, 16, 18, 15, 16, 18, 15, 15, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 351 200 [15, 16, 15, 16, 17, 15, 16, 18, 16, 15, 17, 16, 16, 15, 15, 17, 15, 15, 16, 17, 16, 15, 18, 16, 15, 14, 17, 16, 14, 15, 15, 15, 15, 15, 15, 16, 15, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 351 240 [18, 16, 14, 15, 17, 16, 14, 15, 17, 16, 15, 15, 18, 15, 16, 14, 15, 16, 14, 16, 14, 16, 18, 15, 17, 15, 14, 17, 15, 14, 16, 14, 15, 15, 17, 17, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 351 280 [15, 14, 17, 14, 18, 16, 14, 16, 18, 16, 18, 14, 15, 17, 15, 15, 15, 15, 17, 17, 15, 16, 18, 15, 15, 15, 15, 14, 15, 16, 16, 17, 16, 17, 15, 15, 19, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 352
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 351 320 [15, 15, 15, 17, 14, 15, 15, 15, 16, 20, 15, 15, 17, 16, 16, 17, 15, 14, 16, 16, 15, 15, 16, 14, 15, 16, 16, 15, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 352
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 352 0 [17, 18, 16, 17, 15, 17, 16, 17, 15, 16, 15, 17, 15, 14, 18, 15, 14, 16, 15, 15, 16, 14, 14, 17, 18, 14, 16, 16, 14, 16, 14, 15, 17, 16, 17, 16, 14, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 352 40 [16, 18, 17, 19, 18, 15, 15, 16, 15, 14, 16, 15, 15, 15, 17, 15, 16, 16, 15, 16, 17, 18, 17, 16, 16, 16, 16, 17, 15, 15, 15, 15, 15, 14, 13, 16, 16, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 352 80 [16, 16, 16, 15, 15, 18, 16, 16, 17, 16, 16, 14, 15, 15, 16, 16, 17, 18, 15, 15, 14, 14, 17, 14, 15, 16, 15, 14, 17, 19, 16, 16, 14, 16, 16, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 352 120 [17, 18, 16, 21, 16, 16, 18, 15, 15, 16, 16, 16, 15, 16, 16, 15, 17, 16, 14, 17, 16, 17, 15, 14, 13, 17, 17, 16, 16, 15, 14, 15, 16, 16, 17, 14, 15, 17, 14, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 352 160 [15, 15, 15, 17, 17, 15, 16, 15, 15, 16, 18, 14, 16, 14, 17, 17, 17, 17, 16, 21, 16, 17, 15, 16, 19, 17, 16, 18, 15, 15, 16, 16, 15, 15, 16, 14, 15, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 352 200 [19, 15, 16, 15, 19, 15, 15, 16, 14, 15, 17, 16, 20, 15, 15, 15, 16, 15, 16, 14, 14, 17, 13, 16, 15, 17, 16, 15, 15, 17, 15, 14, 18, 16, 17, 15, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 352 240 [16, 14, 16, 17, 18, 16, 15, 16, 16, 15, 15, 16, 16, 15, 15, 17, 17, 14, 17, 17, 14, 15, 16, 17, 15, 16, 14, 16, 14, 14, 16, 15, 15, 15, 15, 13, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 352 280 [15, 15, 16, 15, 18, 18, 15, 16, 16, 15, 16, 18, 16, 16, 19, 16, 15, 15, 17, 15, 15, 17, 18, 15, 18, 16, 16, 15, 14, 16, 15, 15, 17, 15, 15, 17, 15, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 353
    · exact chkR_good' (L := 33) gsOK
        (show chkR gs 352 320 [17, 17, 17, 17, 15, 14, 16, 14, 16, 15, 17, 15, 14, 14, 16, 15, 15, 15, 17, 16, 17, 15, 16, 16, 14, 16, 17, 16, 16, 19, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 353
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 353 0 [15, 17, 17, 14, 16, 15, 16, 16, 16, 18, 16, 16, 15, 15, 16, 16, 15, 18, 15, 15, 15, 16, 18, 17, 16, 17, 15, 18, 14, 15, 15, 15, 14, 15, 16, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 353 40 [19, 15, 15, 15, 16, 17, 16, 14, 16, 17, 15, 16, 16, 16, 16, 16, 14, 15, 15, 17, 15, 17, 14, 18, 15, 18, 14, 15, 16, 16, 16, 18, 15, 19, 17, 14, 19, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 353 80 [15, 15, 14, 16, 15, 17, 15, 15, 15, 17, 15, 15, 15, 15, 16, 16, 17, 15, 15, 18, 19, 15, 16, 16, 16, 17, 16, 19, 16, 14, 18, 15, 16, 16, 15, 16, 16, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 353 120 [14, 19, 17, 15, 18, 16, 16, 18, 16, 15, 17, 17, 17, 15, 17, 16, 15, 17, 17, 18, 17, 17, 17, 17, 16, 14, 18, 18, 15, 16, 15, 15, 17, 14, 15, 15, 19, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 353 160 [15, 20, 15, 17, 17, 17, 15, 14, 14, 14, 14, 16, 16, 16, 15, 16, 17, 15, 14, 18, 15, 16, 17, 17, 18, 15, 16, 17, 17, 19, 17, 18, 16, 17, 15, 17, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 353 200 [14, 16, 17, 16, 14, 16, 14, 15, 15, 18, 16, 15, 14, 16, 14, 18, 15, 17, 15, 16, 14, 15, 16, 16, 14, 15, 15, 16, 15, 15, 15, 15, 18, 15, 18, 16, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 353 240 [15, 16, 19, 15, 16, 15, 16, 15, 15, 15, 17, 16, 15, 14, 18, 16, 17, 15, 15, 16, 16, 17, 18, 16, 18, 16, 15, 15, 15, 15, 15, 20, 17, 15, 16, 17, 17, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 353 280 [15, 16, 14, 17, 15, 16, 17, 18, 17, 15, 17, 18, 16, 21, 15, 16, 16, 17, 16, 15, 14, 16, 15, 18, 15, 17, 15, 15, 18, 17, 21, 18, 16, 16, 15, 16, 15, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 354
    · exact chkR_good' (L := 34) gsOK
        (show chkR gs 353 320 [19, 16, 15, 15, 16, 15, 15, 18, 15, 15, 16, 17, 14, 14, 14, 15, 16, 13, 15, 16, 16, 20, 16, 14, 15, 14, 14, 15, 18, 15, 14, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 354
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 354 0 [15, 16, 15, 15, 14, 15, 17, 14, 15, 15, 19, 16, 16, 19, 15, 16, 17, 15, 15, 16, 17, 16, 15, 16, 17, 16, 15, 16, 16, 14, 18, 15, 16, 15, 16, 16, 15, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 354 40 [16, 18, 16, 17, 15, 16, 16, 14, 17, 16, 15, 16, 14, 14, 14, 14, 16, 15, 14, 16, 18, 16, 16, 15, 16, 18, 19, 14, 16, 15, 16, 16, 16, 18, 16, 15, 17, 15, 16, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 354 80 [15, 15, 15, 15, 15, 15, 14, 14, 16, 17, 15, 15, 15, 16, 15, 16, 15, 16, 15, 15, 15, 21, 17, 17, 14, 18, 15, 16, 16, 18, 15, 15, 15, 14, 18, 16, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 354 120 [14, 15, 15, 15, 14, 16, 16, 16, 16, 15, 15, 16, 15, 16, 16, 17, 16, 15, 18, 13, 16, 15, 15, 16, 16, 19, 15, 15, 17, 14, 14, 17, 15, 16, 18, 16, 15, 18, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 354 160 [16, 16, 15, 16, 15, 15, 15, 14, 18, 15, 17, 16, 17, 14, 15, 17, 15, 15, 16, 14, 17, 18, 17, 15, 19, 14, 16, 14, 16, 15, 16, 15, 16, 15, 15, 16, 19, 16, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 354 200 [16, 14, 17, 14, 19, 19, 19, 17, 15, 18, 15, 15, 16, 15, 15, 16, 17, 15, 15, 15, 14, 16, 16, 15, 18, 17, 15, 18, 17, 15, 14, 15, 15, 17, 16, 15, 15, 14, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 354 240 [15, 15, 17, 16, 15, 16, 16, 15, 16, 16, 15, 15, 16, 15, 17, 17, 14, 15, 16, 15, 19, 16, 16, 17, 16, 15, 15, 15, 18, 15, 16, 15, 17, 17, 17, 15, 15, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 354 280 [16, 17, 17, 15, 15, 15, 15, 15, 14, 14, 16, 16, 18, 15, 15, 14, 15, 16, 14, 14, 15, 17, 14, 14, 16, 16, 15, 16, 14, 16, 14, 16, 16, 15, 14, 16, 19, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 355
    · exact chkR_good' (L := 35) gsOK
        (show chkR gs 354 320 [16, 16, 17, 18, 16, 17, 18, 15, 16, 17, 16, 15, 16, 17, 17, 18, 15, 17, 16, 16, 16, 17, 17, 16, 15, 16, 16, 16, 15, 16, 15, 15, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 355
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 355 0 [19, 15, 15, 15, 14, 15, 14, 17, 14, 16, 14, 16, 16, 15, 17, 17, 16, 14, 16, 16, 15, 17, 18, 17, 18, 16, 18, 15, 19, 17, 15, 16, 17, 14, 15, 15, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 355 40 [16, 17, 20, 19, 17, 17, 16, 17, 16, 16, 17, 15, 14, 15, 15, 16, 15, 16, 14, 17, 16, 15, 18, 15, 16, 15, 14, 15, 15, 15, 14, 16, 15, 19, 18, 15, 15, 14, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 355 80 [17, 18, 15, 17, 15, 16, 15, 15, 15, 15, 18, 15, 16, 17, 15, 16, 14, 15, 16, 16, 17, 19, 16, 19, 16, 15, 17, 15, 16, 15, 16, 16, 16, 14, 14, 15, 14, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 355 120 [16, 17, 16, 15, 16, 16, 15, 15, 19, 18, 15, 15, 16, 16, 15, 16, 17, 14, 17, 17, 15, 15, 15, 16, 16, 16, 18, 17, 15, 15, 14, 15, 17, 18, 16, 16, 15, 16, 14, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 355 160 [16, 17, 17, 15, 15, 15, 16, 15, 17, 16, 16, 17, 14, 16, 16, 18, 20, 15, 15, 16, 17, 18, 16, 14, 16, 16, 15, 16, 14, 15, 16, 15, 16, 15, 16, 15, 16, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 355 200 [14, 14, 16, 19, 15, 22, 15, 16, 16, 16, 17, 16, 19, 17, 16, 18, 15, 15, 17, 16, 17, 14, 17, 18, 16, 16, 16, 14, 18, 17, 17, 17, 15, 14, 17, 14, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 355 240 [15, 16, 17, 18, 16, 16, 16, 16, 16, 16, 15, 15, 16, 15, 16, 16, 16, 16, 16, 15, 17, 16, 16, 17, 16, 15, 15, 15, 18, 14, 17, 15, 16, 16, 17, 16, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 355 280 [15, 16, 14, 15, 16, 16, 16, 14, 15, 16, 17, 19, 15, 16, 18, 17, 15, 15, 16, 14, 16, 17, 18, 16, 16, 15, 16, 16, 17, 15, 15, 16, 15, 16, 14, 15, 15, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 356
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 355 320 [15, 16, 14, 14, 16, 17, 17, 20, 15, 16, 16, 16, 15, 16, 19, 15, 17, 16, 20, 15, 17, 15, 16, 15, 16, 16, 18, 17, 14, 14, 15, 14, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 356
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 356 0 [15, 16, 16, 16, 15, 16, 16, 16, 16, 15, 15, 15, 15, 16, 16, 14, 14, 15, 15, 14, 16, 17, 15, 16, 17, 16, 18, 17, 16, 15, 16, 16, 16, 16, 16, 16, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 356 40 [16, 17, 14, 16, 16, 15, 16, 16, 15, 15, 16, 16, 17, 14, 14, 16, 14, 14, 16, 15, 15, 14, 18, 15, 15, 15, 13, 16, 15, 15, 15, 14, 16, 15, 16, 15, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 356 80 [16, 15, 16, 15, 14, 16, 17, 18, 17, 17, 16, 16, 16, 15, 16, 17, 16, 15, 16, 16, 14, 15, 16, 16, 15, 15, 15, 15, 14, 15, 15, 17, 14, 17, 16, 14, 16, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 356 120 [17, 17, 16, 18, 15, 15, 16, 14, 16, 14, 15, 17, 15, 15, 15, 16, 17, 15, 16, 15, 19, 15, 18, 17, 14, 16, 15, 15, 17, 17, 15, 16, 15, 19, 19, 16, 16, 17, 19, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 356 160 [16, 15, 17, 18, 15, 17, 16, 18, 16, 16, 15, 15, 18, 16, 17, 17, 15, 16, 14, 16, 17, 15, 19, 15, 17, 16, 15, 17, 16, 16, 16, 17, 16, 17, 18, 15, 16, 17, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 356 200 [17, 16, 20, 15, 19, 15, 15, 15, 16, 20, 18, 14, 13, 16, 16, 16, 17, 16, 15, 15, 16, 14, 17, 17, 16, 18, 15, 14, 16, 17, 17, 15, 18, 19, 14, 17, 15, 18, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 356 240 [16, 15, 14, 17, 14, 15, 16, 16, 14, 16, 15, 16, 14, 20, 16, 16, 14, 18, 17, 16, 16, 15, 15, 15, 14, 16, 15, 14, 15, 15, 17, 17, 15, 16, 21, 17, 15, 17, 22, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 356 280 [16, 16, 15, 16, 15, 18, 17, 14, 16, 18, 15, 16, 16, 15, 19, 18, 18, 16, 16, 18, 15, 16, 16, 17, 15, 14, 15, 18, 16, 15, 15, 14, 16, 15, 18, 15, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 357
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 356 320 [15, 18, 15, 18, 16, 16, 15, 16, 15, 15, 16, 17, 16, 15, 16, 17, 17, 16, 15, 16, 19, 15, 15, 15, 14, 16, 15, 15, 15, 14, 17, 16, 16, 17, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 357
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 357 0 [17, 15, 17, 14, 14, 17, 16, 14, 17, 16, 21, 14, 16, 16, 15, 15, 16, 17, 15, 14, 16, 14, 14, 16, 15, 17, 15, 16, 14, 18, 15, 14, 17, 16, 21, 16, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 357 40 [15, 17, 17, 14, 15, 14, 16, 16, 17, 17, 16, 18, 15, 16, 16, 15, 16, 15, 16, 18, 17, 16, 14, 19, 16, 15, 19, 15, 15, 16, 15, 16, 15, 17, 15, 19, 16, 16, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 357 80 [15, 16, 14, 15, 16, 17, 15, 16, 15, 14, 16, 16, 14, 17, 15, 16, 19, 16, 16, 15, 16, 19, 17, 20, 15, 16, 14, 17, 16, 17, 14, 15, 16, 16, 17, 15, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 357 120 [16, 15, 18, 15, 16, 15, 15, 17, 17, 15, 17, 16, 18, 15, 15, 15, 16, 16, 14, 15, 15, 16, 17, 15, 15, 18, 16, 15, 15, 15, 15, 16, 15, 14, 15, 15, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 357 160 [17, 14, 16, 15, 14, 15, 19, 15, 15, 18, 16, 15, 17, 15, 16, 17, 15, 15, 17, 18, 15, 18, 15, 17, 14, 16, 15, 16, 16, 15, 16, 17, 14, 17, 14, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 357 200 [15, 15, 17, 18, 16, 16, 20, 16, 17, 15, 15, 15, 17, 19, 13, 19, 18, 16, 16, 17, 17, 15, 14, 16, 15, 15, 15, 15, 15, 19, 18, 15, 16, 15, 17, 17, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 357 240 [17, 14, 16, 17, 18, 17, 19, 16, 13, 17, 18, 14, 20, 15, 15, 16, 15, 14, 17, 17, 16, 15, 16, 16, 19, 15, 16, 20, 15, 15, 18, 17, 14, 16, 16, 18, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 357 280 [20, 16, 16, 14, 17, 16, 16, 16, 16, 15, 17, 17, 16, 15, 16, 16, 15, 16, 17, 18, 16, 14, 14, 18, 15, 16, 15, 17, 15, 14, 16, 14, 17, 17, 15, 17, 15, 17, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 358
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 357 320 [15, 15, 15, 15, 14, 16, 15, 15, 19, 16, 15, 15, 15, 15, 18, 15, 17, 16, 18, 15, 16, 16, 16, 18, 15, 15, 15, 15, 16, 19, 14, 16, 17, 15, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 358
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 358 0 [19, 15, 17, 16, 16, 16, 16, 13, 17, 19, 15, 16, 15, 15, 16, 16, 19, 14, 16, 17, 14, 14, 16, 16, 18, 15, 16, 15, 17, 16, 15, 15, 16, 17, 15, 14, 16, 20, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 358 40 [16, 17, 17, 16, 14, 15, 15, 16, 15, 16, 16, 14, 16, 15, 15, 15, 15, 16, 16, 16, 15, 16, 16, 15, 16, 15, 15, 18, 15, 16, 15, 15, 15, 17, 17, 15, 20, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 358 80 [15, 15, 16, 14, 15, 16, 16, 16, 16, 16, 16, 16, 16, 14, 16, 15, 15, 18, 17, 16, 14, 16, 15, 16, 15, 14, 16, 15, 15, 16, 15, 15, 16, 17, 14, 15, 18, 16, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 358 120 [16, 16, 15, 16, 16, 15, 16, 18, 15, 14, 15, 19, 15, 15, 16, 16, 14, 14, 15, 16, 15, 14, 15, 16, 14, 16, 18, 14, 15, 15, 17, 19, 15, 16, 16, 16, 15, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 358 160 [16, 15, 15, 16, 19, 15, 15, 15, 17, 17, 15, 15, 15, 14, 16, 14, 16, 17, 19, 16, 15, 18, 16, 15, 18, 16, 17, 16, 15, 15, 16, 15, 16, 17, 16, 17, 16, 15, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 358 200 [16, 16, 16, 16, 16, 15, 18, 16, 16, 17, 16, 17, 17, 17, 16, 15, 16, 17, 15, 17, 15, 14, 15, 15, 15, 16, 15, 15, 17, 14, 15, 16, 16, 16, 16, 17, 14, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 358 240 [16, 19, 17, 17, 16, 17, 19, 15, 17, 15, 17, 15, 15, 17, 16, 16, 16, 16, 16, 14, 16, 15, 15, 16, 15, 16, 15, 15, 15, 16, 15, 15, 15, 15, 16, 17, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 358 280 [18, 18, 15, 15, 17, 16, 15, 16, 16, 15, 15, 16, 16, 16, 15, 16, 15, 17, 17, 16, 15, 17, 16, 15, 16, 16, 16, 15, 20, 17, 16, 19, 14, 17, 16, 17, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 359
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 358 320 [15, 15, 16, 15, 17, 16, 14, 16, 14, 16, 16, 15, 17, 15, 14, 19, 18, 14, 16, 14, 15, 16, 15, 15, 18, 16, 14, 16, 17, 19, 17, 16, 15, 17, 18, 16, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 359
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 359 0 [14, 16, 15, 19, 17, 18, 17, 16, 16, 16, 16, 15, 15, 16, 15, 15, 16, 15, 16, 16, 16, 15, 16, 16, 16, 15, 15, 15, 14, 15, 16, 17, 15, 14, 17, 14, 16, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 359 40 [14, 16, 15, 16, 15, 16, 15, 18, 17, 14, 15, 15, 14, 17, 16, 14, 15, 15, 15, 17, 15, 15, 15, 17, 18, 15, 14, 16, 17, 15, 15, 17, 16, 17, 16, 16, 16, 18, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 359 80 [15, 15, 16, 17, 16, 15, 16, 14, 17, 15, 15, 18, 15, 16, 14, 18, 15, 16, 16, 18, 16, 14, 15, 15, 14, 16, 18, 15, 17, 17, 15, 15, 14, 15, 15, 17, 15, 17, 15, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 359 120 [18, 15, 14, 15, 16, 15, 16, 14, 16, 18, 15, 16, 13, 15, 15, 17, 16, 21, 16, 16, 15, 17, 18, 15, 16, 15, 15, 21, 16, 17, 18, 15, 16, 17, 13, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 359 160 [15, 17, 16, 16, 16, 15, 16, 15, 16, 16, 15, 15, 15, 16, 18, 19, 16, 16, 16, 14, 15, 16, 16, 15, 17, 16, 16, 13, 18, 15, 18, 15, 16, 15, 15, 15, 16, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 359 200 [17, 16, 15, 15, 16, 16, 19, 17, 17, 17, 17, 14, 16, 17, 16, 15, 14, 16, 16, 18, 16, 15, 15, 15, 17, 18, 16, 16, 16, 15, 16, 15, 15, 14, 13, 17, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 359 240 [13, 16, 18, 14, 14, 16, 16, 17, 16, 20, 18, 17, 14, 15, 17, 14, 15, 15, 18, 17, 17, 17, 16, 15, 15, 15, 17, 15, 15, 16, 15, 16, 14, 17, 18, 16, 15, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 359 280 [15, 15, 17, 15, 15, 17, 18, 17, 16, 15, 17, 17, 16, 14, 17, 14, 15, 14, 17, 17, 16, 18, 15, 18, 17, 15, 17, 16, 15, 14, 16, 18, 18, 15, 16, 18, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 359 320 [17, 15, 17, 14, 17, 17, 16, 15, 15, 14, 17, 15, 19, 14, 16, 15, 16, 18, 15, 16, 18, 16, 15, 15, 16, 18, 15, 15, 16, 15, 15, 17, 15, 17, 16, 15, 16, 15, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 360
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 360 0 [14, 14, 15, 16, 16, 15, 17, 15, 15, 16, 15, 14, 15, 17, 16, 15, 15, 15, 16, 15, 18, 14, 19, 17, 16, 16, 17, 16, 17, 15, 15, 17, 14, 17, 15, 17, 16, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 360 40 [18, 18, 17, 20, 16, 16, 15, 15, 17, 15, 14, 15, 16, 17, 15, 16, 16, 16, 15, 15, 17, 15, 16, 19, 16, 15, 15, 15, 14, 18, 16, 15, 14, 15, 17, 18, 14, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 360 80 [15, 16, 16, 14, 17, 16, 15, 17, 15, 15, 15, 16, 16, 16, 16, 16, 17, 16, 17, 16, 15, 15, 17, 16, 17, 17, 14, 15, 17, 16, 14, 16, 16, 17, 16, 18, 18, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 360 120 [16, 15, 14, 17, 15, 16, 21, 16, 16, 15, 15, 17, 15, 15, 15, 18, 16, 16, 16, 15, 16, 16, 17, 15, 14, 16, 14, 17, 16, 14, 19, 14, 16, 16, 15, 18, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 360 160 [18, 20, 15, 17, 15, 17, 20, 18, 15, 17, 18, 13, 13, 15, 15, 15, 17, 15, 16, 16, 14, 15, 16, 15, 15, 17, 14, 17, 16, 14, 15, 16, 14, 17, 15, 15, 14, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 360 200 [15, 16, 14, 19, 16, 16, 17, 16, 15, 16, 15, 15, 16, 17, 15, 16, 16, 18, 18, 17, 16, 16, 14, 14, 17, 17, 17, 15, 16, 16, 16, 16, 16, 13, 16, 16, 16, 20, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 360 240 [16, 15, 16, 18, 15, 14, 15, 17, 19, 16, 16, 15, 18, 15, 15, 15, 13, 15, 16, 15, 18, 15, 15, 15, 19, 14, 14, 15, 15, 15, 18, 16, 16, 14, 17, 16, 14, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 360 280 [18, 16, 15, 16, 16, 17, 16, 20, 16, 15, 15, 15, 16, 16, 15, 18, 16, 18, 15, 15, 18, 18, 15, 15, 15, 16, 17, 15, 16, 15, 15, 15, 17, 16, 15, 16, 17, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 360 320 [17, 15, 15, 17, 16, 16, 15, 17, 16, 17, 15, 17, 15, 15, 14, 17, 15, 14, 15, 20, 17, 15, 20, 19, 16, 14, 17, 16, 17, 16, 15, 14, 15, 15, 14, 14, 18, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 361
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 360 360 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 361
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 361 0 [21, 14, 16, 18, 16, 14, 16, 18, 15, 16, 14, 18, 15, 17, 15, 15, 17, 16, 15, 16, 15, 17, 14, 17, 17, 15, 17, 16, 14, 14, 18, 16, 18, 16, 15, 14, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 361 40 [15, 18, 16, 16, 16, 16, 16, 18, 14, 15, 14, 19, 16, 16, 15, 15, 15, 16, 17, 14, 15, 15, 14, 14, 15, 14, 16, 19, 17, 16, 15, 14, 15, 16, 15, 15, 16, 15, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 361 80 [15, 14, 18, 15, 16, 19, 16, 14, 15, 15, 17, 15, 14, 14, 15, 17, 15, 15, 17, 15, 15, 16, 16, 18, 15, 15, 17, 18, 16, 17, 18, 15, 15, 16, 16, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 361 120 [15, 16, 16, 17, 17, 16, 15, 16, 15, 16, 15, 16, 14, 17, 16, 15, 14, 16, 15, 16, 16, 15, 16, 16, 16, 16, 17, 16, 16, 15, 15, 14, 15, 16, 16, 15, 17, 19, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 361 160 [18, 17, 16, 15, 15, 20, 16, 15, 18, 15, 15, 16, 15, 16, 19, 15, 15, 16, 17, 14, 17, 18, 14, 13, 14, 19, 16, 15, 15, 15, 17, 19, 16, 15, 17, 14, 15, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 361 200 [17, 15, 16, 16, 14, 16, 18, 18, 16, 16, 15, 15, 17, 18, 16, 16, 16, 15, 18, 15, 16, 15, 16, 15, 14, 17, 15, 16, 15, 16, 14, 13, 18, 15, 14, 17, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 361 240 [15, 16, 14, 16, 15, 15, 16, 15, 15, 16, 16, 16, 16, 15, 16, 16, 15, 16, 14, 18, 18, 16, 15, 16, 15, 16, 15, 15, 18, 16, 16, 17, 15, 15, 18, 16, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 361 280 [15, 18, 17, 14, 16, 15, 15, 15, 18, 16, 15, 16, 14, 16, 14, 14, 19, 17, 16, 15, 16, 15, 16, 14, 17, 16, 14, 16, 16, 15, 16, 14, 15, 16, 15, 16, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 361 320 [20, 15, 15, 16, 16, 16, 15, 15, 17, 18, 16, 16, 18, 15, 17, 16, 18, 17, 15, 17, 19, 15, 16, 15, 16, 14, 15, 17, 15, 14, 16, 16, 14, 16, 16, 16, 13, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 362
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 361 360 [16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
