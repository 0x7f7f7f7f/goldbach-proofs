import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL19 : List Nat := [395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405]

set_option maxHeartbeats 0 in
theorem rowsOK19 : ∀ t ∈ rowsL19, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 395
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 395 0 [16, 17, 15, 17, 17, 16, 18, 16, 15, 17, 14, 16, 15, 15, 16, 17, 16, 16, 15, 16, 17, 14, 17, 15, 17, 16, 15, 15, 15, 18, 14, 16, 16, 18, 16, 15, 15, 18, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 395 40 [14, 16, 17, 15, 15, 15, 15, 16, 16, 13, 15, 16, 16, 15, 15, 18, 17, 16, 16, 14, 17, 15, 15, 13, 15, 16, 19, 14, 14, 17, 16, 14, 16, 17, 16, 15, 15, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 395 80 [16, 15, 15, 16, 16, 15, 15, 16, 16, 14, 15, 13, 15, 17, 15, 17, 15, 15, 19, 16, 15, 16, 16, 18, 16, 17, 16, 15, 18, 16, 16, 16, 14, 14, 15, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 395 120 [18, 16, 17, 16, 14, 18, 18, 19, 14, 17, 16, 15, 15, 19, 15, 19, 16, 16, 16, 17, 17, 16, 14, 16, 16, 16, 15, 14, 17, 16, 15, 18, 16, 14, 15, 16, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 395 160 [16, 17, 14, 15, 16, 16, 15, 17, 16, 17, 16, 15, 16, 17, 15, 16, 15, 17, 16, 15, 14, 14, 16, 15, 16, 15, 14, 16, 16, 15, 14, 15, 16, 16, 18, 15, 14, 18, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 395 200 [17, 16, 15, 15, 14, 16, 17, 16, 14, 15, 15, 18, 19, 15, 16, 16, 16, 16, 16, 15, 16, 15, 16, 16, 16, 17, 15, 17, 15, 15, 16, 16, 16, 18, 16, 15, 14, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 395 240 [15, 16, 13, 15, 16, 18, 14, 14, 17, 17, 15, 18, 14, 16, 15, 18, 17, 17, 17, 18, 18, 16, 16, 15, 15, 15, 15, 16, 15, 15, 14, 16, 18, 16, 14, 14, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 395 280 [15, 16, 17, 17, 14, 15, 16, 15, 16, 17, 15, 15, 16, 16, 17, 15, 14, 15, 15, 15, 15, 17, 15, 15, 15, 16, 16, 15, 15, 19, 16, 16, 16, 17, 15, 16, 18, 14, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 395 320 [15, 16, 19, 15, 16, 15, 15, 16, 16, 15, 17, 15, 18, 15, 16, 15, 15, 17, 19, 16, 17, 14, 15, 15, 15, 15, 15, 15, 16, 17, 16, 14, 16, 17, 18, 16, 15, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 396
    · exact chkR_good' (L := 36) gsOK
        (show chkR gs 395 360 [15, 16, 16, 16, 20, 16, 16, 17, 14, 16, 15, 16, 15, 15, 15, 15, 15, 16, 14, 15, 16, 16, 17, 16, 16, 16, 15, 16, 16, 16, 15, 16, 18, 16, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 396
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 396 0 [16, 15, 17, 16, 17, 17, 17, 17, 15, 14, 15, 17, 18, 16, 16, 16, 17, 15, 16, 16, 14, 15, 16, 15, 15, 15, 17, 17, 17, 16, 14, 17, 15, 18, 16, 15, 15, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 396 40 [15, 16, 16, 17, 16, 16, 15, 18, 15, 16, 16, 16, 14, 15, 21, 15, 18, 18, 16, 17, 14, 18, 16, 15, 15, 15, 15, 18, 16, 15, 14, 16, 17, 15, 15, 15, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 396 80 [15, 15, 15, 15, 17, 16, 15, 16, 17, 15, 14, 16, 16, 15, 17, 16, 15, 15, 14, 16, 15, 17, 17, 16, 15, 17, 15, 15, 15, 15, 15, 15, 17, 17, 15, 16, 18, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 396 120 [18, 14, 16, 17, 16, 17, 17, 18, 17, 16, 16, 15, 17, 15, 14, 16, 17, 17, 16, 16, 15, 16, 18, 15, 15, 16, 16, 15, 15, 17, 15, 15, 14, 16, 15, 15, 16, 14, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 396 160 [16, 16, 17, 16, 15, 16, 15, 17, 15, 16, 16, 16, 16, 15, 18, 16, 16, 15, 15, 16, 17, 18, 15, 17, 18, 15, 16, 19, 18, 15, 16, 15, 18, 15, 17, 16, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 396 200 [15, 16, 14, 16, 17, 17, 17, 16, 17, 14, 17, 15, 15, 15, 14, 15, 16, 15, 15, 15, 17, 19, 16, 16, 14, 15, 17, 16, 19, 17, 17, 16, 18, 16, 17, 16, 16, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 396 240 [15, 16, 16, 14, 17, 15, 16, 15, 19, 16, 15, 16, 14, 17, 20, 17, 18, 16, 15, 15, 16, 15, 15, 15, 16, 17, 16, 19, 14, 16, 14, 16, 16, 15, 14, 14, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 396 280 [16, 14, 15, 16, 15, 15, 15, 17, 15, 20, 15, 20, 15, 17, 17, 16, 14, 16, 15, 16, 17, 16, 16, 15, 15, 16, 14, 17, 16, 16, 15, 15, 17, 15, 15, 17, 17, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 396 320 [16, 15, 16, 14, 14, 14, 17, 15, 16, 15, 15, 15, 19, 15, 15, 16, 15, 16, 14, 16, 17, 14, 14, 18, 18, 15, 15, 15, 19, 18, 16, 16, 17, 18, 15, 19, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 397
    · exact chkR_good' (L := 37) gsOK
        (show chkR gs 396 360 [14, 17, 15, 15, 16, 15, 16, 14, 16, 17, 15, 16, 15, 16, 19, 14, 17, 17, 15, 15, 17, 16, 18, 17, 15, 16, 15, 14, 15, 17, 15, 15, 16, 15, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 397
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 397 0 [18, 17, 15, 16, 15, 16, 16, 15, 16, 15, 18, 16, 17, 16, 14, 16, 16, 16, 15, 14, 13, 15, 16, 17, 14, 15, 14, 15, 16, 15, 16, 14, 14, 16, 17, 16, 18, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 397 40 [15, 13, 14, 16, 15, 16, 16, 20, 15, 16, 16, 16, 15, 15, 15, 15, 17, 17, 18, 16, 15, 15, 16, 15, 16, 16, 17, 16, 17, 15, 17, 16, 16, 15, 17, 16, 19, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 397 80 [16, 15, 19, 15, 15, 17, 15, 18, 15, 16, 15, 15, 15, 14, 15, 15, 16, 17, 15, 16, 20, 15, 14, 14, 18, 16, 17, 16, 14, 20, 17, 15, 16, 17, 15, 16, 17, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 397 120 [16, 15, 18, 16, 15, 18, 16, 16, 20, 16, 14, 13, 14, 16, 14, 17, 15, 15, 15, 15, 18, 16, 18, 15, 16, 18, 15, 16, 15, 16, 16, 18, 14, 16, 17, 15, 15, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 397 160 [16, 15, 15, 16, 18, 15, 13, 16, 19, 15, 15, 15, 17, 14, 14, 15, 19, 16, 16, 16, 17, 14, 14, 16, 14, 15, 16, 16, 16, 15, 16, 17, 14, 16, 16, 15, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 397 200 [15, 16, 14, 14, 16, 20, 16, 17, 15, 18, 17, 16, 14, 15, 16, 16, 16, 18, 14, 16, 17, 17, 16, 15, 19, 15, 15, 14, 16, 16, 15, 15, 17, 16, 17, 15, 16, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 397 240 [15, 15, 20, 14, 16, 15, 15, 14, 16, 15, 17, 19, 20, 18, 15, 16, 15, 16, 15, 17, 17, 15, 17, 17, 15, 15, 16, 15, 16, 14, 15, 17, 15, 15, 16, 14, 15, 15, 15, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 397 280 [14, 17, 15, 18, 16, 14, 16, 16, 15, 15, 17, 15, 15, 15, 17, 14, 16, 15, 17, 17, 16, 16, 17, 16, 18, 16, 15, 16, 15, 18, 16, 15, 15, 17, 14, 17, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 397 320 [15, 15, 16, 14, 15, 14, 15, 19, 16, 16, 15, 14, 16, 15, 13, 15, 15, 14, 18, 16, 15, 17, 15, 18, 20, 17, 15, 14, 15, 15, 16, 15, 15, 17, 16, 18, 16, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 398
    · exact chkR_good' (L := 38) gsOK
        (show chkR gs 397 360 [15, 16, 16, 16, 16, 15, 17, 19, 17, 19, 17, 15, 16, 18, 17, 14, 15, 16, 16, 14, 15, 15, 16, 16, 17, 17, 15, 16, 17, 18, 14, 17, 15, 16, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 398
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 398 0 [16, 16, 17, 16, 18, 17, 15, 16, 16, 16, 15, 17, 18, 17, 17, 16, 17, 16, 16, 16, 14, 15, 15, 16, 17, 14, 15, 15, 16, 17, 14, 15, 16, 15, 18, 15, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 398 40 [15, 20, 15, 16, 17, 16, 14, 18, 15, 14, 19, 15, 15, 15, 15, 21, 16, 15, 14, 13, 16, 16, 15, 15, 14, 14, 16, 14, 16, 15, 15, 14, 17, 13, 15, 16, 15, 16, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 398 80 [13, 16, 15, 16, 17, 15, 17, 16, 16, 15, 18, 14, 15, 19, 15, 15, 15, 15, 16, 18, 19, 16, 15, 18, 15, 16, 17, 15, 16, 15, 20, 16, 15, 16, 14, 16, 14, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 398 120 [15, 18, 16, 15, 14, 14, 16, 16, 14, 15, 18, 16, 15, 16, 15, 16, 18, 16, 15, 17, 16, 16, 15, 16, 15, 16, 17, 15, 18, 15, 15, 15, 16, 14, 15, 15, 16, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 398 160 [15, 16, 15, 15, 16, 15, 16, 16, 15, 15, 14, 15, 15, 16, 17, 15, 17, 17, 16, 15, 15, 15, 15, 17, 17, 14, 14, 16, 16, 18, 17, 16, 15, 14, 15, 16, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 398 200 [16, 15, 17, 15, 19, 17, 15, 17, 16, 15, 17, 16, 17, 14, 14, 15, 16, 17, 15, 15, 16, 15, 16, 17, 15, 17, 15, 17, 16, 17, 16, 16, 19, 18, 17, 15, 17, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 398 240 [15, 16, 15, 16, 15, 17, 16, 16, 15, 17, 15, 15, 16, 17, 16, 17, 15, 14, 16, 16, 16, 15, 15, 15, 16, 15, 15, 18, 15, 15, 15, 17, 17, 16, 16, 16, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 398 280 [15, 14, 15, 18, 15, 17, 18, 16, 16, 16, 17, 15, 15, 15, 16, 16, 16, 15, 14, 16, 14, 15, 14, 14, 17, 16, 17, 14, 14, 17, 17, 15, 16, 15, 15, 14, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 398 320 [16, 15, 16, 15, 17, 15, 13, 17, 16, 16, 15, 16, 15, 16, 15, 16, 16, 18, 14, 15, 15, 17, 17, 17, 16, 17, 14, 15, 16, 17, 15, 15, 16, 16, 14, 15, 16, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 399
    · exact chkR_good' (L := 39) gsOK
        (show chkR gs 398 360 [15, 17, 15, 15, 16, 16, 16, 18, 16, 17, 16, 14, 15, 16, 16, 16, 16, 17, 15, 15, 15, 14, 18, 15, 18, 14, 18, 15, 18, 15, 17, 19, 16, 15, 16, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 399
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 399 0 [15, 15, 17, 16, 18, 17, 17, 17, 14, 15, 16, 16, 16, 15, 16, 17, 15, 15, 16, 15, 18, 16, 16, 18, 17, 15, 19, 18, 17, 16, 15, 16, 15, 16, 18, 15, 15, 16, 17, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 399 40 [18, 15, 14, 17, 16, 16, 16, 16, 15, 18, 16, 16, 14, 17, 14, 17, 19, 15, 16, 15, 15, 17, 16, 14, 15, 14, 17, 18, 14, 16, 16, 16, 14, 16, 17, 14, 16, 14, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 399 80 [15, 15, 15, 16, 15, 18, 17, 17, 15, 15, 15, 15, 14, 16, 16, 16, 17, 18, 15, 15, 16, 18, 17, 15, 18, 19, 16, 15, 15, 15, 17, 15, 15, 16, 15, 16, 16, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 399 120 [15, 18, 16, 16, 14, 18, 17, 17, 19, 14, 15, 15, 15, 15, 15, 14, 15, 16, 16, 16, 17, 14, 16, 16, 16, 16, 15, 15, 16, 16, 18, 15, 15, 15, 17, 16, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 399 160 [17, 17, 16, 14, 14, 17, 15, 15, 15, 15, 15, 17, 16, 16, 13, 16, 16, 15, 17, 14, 16, 15, 16, 16, 14, 15, 15, 15, 14, 15, 14, 14, 16, 14, 20, 19, 15, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 399 200 [17, 15, 16, 14, 15, 17, 15, 15, 17, 16, 16, 17, 14, 15, 18, 16, 16, 16, 15, 16, 16, 17, 16, 18, 16, 14, 17, 15, 15, 15, 16, 16, 16, 14, 15, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 399 240 [15, 15, 13, 16, 17, 13, 14, 14, 17, 16, 16, 17, 14, 15, 15, 16, 17, 14, 15, 16, 16, 19, 15, 15, 15, 16, 15, 17, 15, 14, 17, 17, 16, 20, 14, 14, 14, 21, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 399 280 [16, 16, 16, 16, 15, 15, 16, 16, 16, 16, 16, 15, 17, 18, 18, 15, 19, 16, 15, 17, 14, 15, 16, 17, 14, 16, 17, 16, 16, 16, 15, 18, 14, 14, 16, 16, 16, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 399 320 [15, 16, 16, 17, 14, 15, 16, 15, 15, 16, 16, 17, 18, 15, 15, 14, 16, 15, 16, 15, 16, 15, 18, 15, 16, 15, 16, 15, 16, 14, 15, 15, 14, 17, 17, 18, 15, 14, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 399 360 [17, 15, 15, 15, 16, 15, 15, 20, 15, 16, 16, 20, 19, 16, 17, 15, 14, 15, 19, 14, 14, 17, 16, 16, 16, 15, 15, 16, 16, 16, 16, 15, 16, 16, 15, 15, 16, 15, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 400
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 400 0 [19, 15, 15, 14, 15, 15, 15, 19, 16, 15, 15, 17, 15, 16, 15, 19, 17, 16, 17, 15, 16, 17, 17, 15, 16, 16, 16, 14, 17, 16, 15, 15, 15, 15, 14, 15, 14, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 400 40 [16, 17, 16, 17, 18, 17, 15, 15, 18, 14, 15, 18, 17, 16, 16, 18, 17, 16, 14, 15, 15, 16, 16, 15, 14, 14, 16, 16, 16, 15, 19, 16, 16, 16, 16, 15, 15, 14, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 400 80 [15, 16, 15, 16, 17, 17, 17, 15, 16, 15, 16, 18, 14, 14, 15, 16, 16, 14, 15, 17, 16, 16, 16, 17, 18, 16, 17, 16, 16, 15, 16, 17, 15, 13, 14, 16, 16, 17, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 400 120 [16, 14, 15, 16, 14, 16, 16, 17, 15, 17, 15, 15, 15, 14, 15, 15, 14, 13, 15, 17, 15, 15, 17, 16, 17, 16, 14, 16, 15, 16, 17, 15, 16, 16, 18, 17, 14, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 400 160 [17, 16, 16, 14, 14, 15, 17, 18, 15, 15, 17, 17, 16, 15, 15, 16, 15, 18, 19, 15, 16, 14, 15, 14, 16, 16, 15, 15, 16, 16, 16, 15, 15, 17, 17, 15, 15, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 400 200 [15, 16, 16, 18, 16, 16, 17, 17, 15, 15, 14, 17, 16, 16, 18, 16, 15, 15, 16, 17, 16, 17, 17, 16, 15, 14, 17, 17, 15, 16, 16, 16, 15, 16, 15, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 400 240 [14, 15, 14, 15, 17, 15, 15, 17, 17, 15, 15, 17, 16, 15, 16, 15, 15, 15, 16, 14, 15, 15, 17, 19, 15, 17, 15, 16, 15, 17, 16, 17, 15, 18, 17, 16, 15, 17, 17, 20] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 400 280 [16, 15, 16, 18, 16, 18, 14, 16, 17, 15, 16, 17, 17, 16, 15, 15, 15, 14, 16, 17, 16, 15, 15, 15, 15, 15, 16, 15, 15, 17, 17, 17, 15, 15, 18, 18, 17, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 400 320 [15, 14, 17, 15, 15, 16, 15, 16, 16, 14, 15, 16, 15, 17, 17, 18, 16, 20, 16, 15, 17, 16, 16, 16, 16, 17, 15, 14, 15, 15, 18, 16, 15, 18, 14, 17, 17, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 400 360 [16, 17, 14, 18, 16, 14, 15, 16, 14, 14, 16, 17, 15, 15, 14, 16, 19, 16, 15, 16, 15, 15, 15, 17, 14, 15, 19, 16, 16, 15, 16, 15, 16, 16, 15, 16, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 401
    · exact chkR_good' (L := 1) gsOK
        (show chkR gs 400 400 [16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 401
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 401 0 [19, 15, 16, 16, 16, 15, 16, 15, 15, 15, 18, 18, 17, 16, 13, 20, 16, 16, 16, 19, 16, 16, 16, 17, 15, 14, 14, 15, 16, 15, 16, 16, 16, 17, 14, 14, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 401 40 [15, 16, 19, 16, 17, 15, 14, 16, 16, 16, 16, 17, 19, 15, 15, 16, 14, 16, 16, 16, 17, 15, 16, 16, 16, 16, 17, 14, 15, 15, 21, 16, 16, 14, 17, 16, 16, 16, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 401 80 [18, 15, 14, 15, 16, 17, 15, 14, 16, 15, 16, 14, 14, 14, 17, 16, 15, 13, 16, 15, 18, 16, 19, 17, 17, 18, 15, 14, 16, 18, 15, 21, 18, 17, 15, 16, 18, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 401 120 [17, 16, 14, 16, 18, 16, 16, 16, 17, 15, 15, 16, 16, 16, 15, 15, 14, 17, 15, 15, 14, 15, 15, 15, 15, 15, 17, 15, 14, 14, 18, 17, 15, 16, 15, 17, 17, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 401 160 [17, 15, 16, 16, 15, 17, 18, 15, 17, 20, 15, 15, 19, 17, 17, 15, 16, 17, 17, 19, 15, 16, 18, 14, 17, 16, 15, 16, 15, 16, 15, 17, 17, 18, 16, 15, 17, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 401 200 [16, 15, 16, 17, 16, 17, 15, 16, 15, 15, 16, 16, 15, 15, 14, 17, 16, 16, 14, 14, 15, 13, 15, 17, 14, 17, 14, 16, 15, 16, 15, 15, 14, 14, 16, 15, 20, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 401 240 [17, 15, 16, 16, 14, 19, 18, 15, 20, 16, 19, 16, 17, 14, 18, 15, 16, 15, 15, 18, 17, 16, 14, 18, 16, 14, 18, 16, 15, 15, 15, 16, 15, 17, 15, 17, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 401 280 [14, 16, 16, 14, 16, 16, 16, 15, 17, 16, 17, 17, 17, 17, 15, 16, 16, 15, 14, 15, 15, 17, 14, 21, 16, 14, 15, 17, 16, 17, 16, 16, 15, 15, 19, 17, 14, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 401 320 [14, 17, 15, 15, 16, 15, 15, 17, 18, 15, 14, 16, 15, 18, 16, 15, 15, 16, 17, 16, 14, 18, 15, 16, 15, 15, 16, 16, 15, 18, 16, 16, 16, 14, 14, 17, 17, 17, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 401 360 [18, 16, 16, 16, 15, 15, 15, 16, 14, 15, 16, 15, 17, 15, 14, 15, 16, 16, 15, 14, 17, 16, 15, 15, 16, 15, 16, 16, 15, 15, 17, 14, 17, 16, 17, 17, 15, 17, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 402
    · exact chkR_good' (L := 2) gsOK
        (show chkR gs 401 400 [16, 13] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 402
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 402 0 [18, 20, 15, 15, 14, 18, 15, 20, 17, 16, 21, 14, 16, 17, 17, 16, 17, 16, 14, 22, 15, 16, 16, 15, 15, 13, 16, 17, 17, 17, 16, 16, 16, 15, 15, 16, 14, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 402 40 [16, 14, 15, 15, 16, 15, 17, 16, 15, 16, 14, 15, 17, 16, 16, 15, 16, 17, 17, 17, 17, 17, 20, 16, 16, 15, 17, 16, 16, 19, 17, 18, 16, 16, 16, 14, 17, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 402 80 [16, 15, 16, 19, 18, 15, 17, 17, 16, 14, 14, 16, 16, 17, 17, 15, 16, 18, 15, 14, 15, 16, 14, 15, 15, 17, 16, 15, 15, 16, 16, 14, 15, 18, 15, 16, 16, 15, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 402 120 [16, 16, 17, 19, 16, 15, 15, 16, 17, 15, 15, 18, 17, 15, 15, 17, 15, 16, 16, 16, 16, 14, 15, 16, 17, 18, 13, 16, 15, 19, 16, 16, 15, 15, 15, 16, 19, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 402 160 [15, 17, 16, 15, 15, 19, 16, 15, 15, 15, 17, 15, 17, 15, 15, 16, 16, 19, 16, 17, 15, 15, 16, 17, 19, 16, 17, 15, 16, 17, 18, 16, 16, 17, 14, 15, 17, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 402 200 [15, 16, 16, 15, 15, 16, 15, 15, 15, 15, 15, 15, 16, 21, 15, 15, 16, 16, 15, 14, 14, 14, 16, 16, 15, 16, 15, 15, 15, 15, 15, 18, 14, 16, 15, 16, 15, 14, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 402 240 [18, 17, 18, 15, 16, 19, 17, 14, 15, 16, 17, 15, 18, 18, 16, 14, 15, 14, 15, 14, 16, 22, 15, 14, 15, 16, 16, 14, 13, 14, 18, 16, 15, 14, 15, 15, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 402 280 [16, 17, 15, 16, 16, 15, 15, 15, 16, 16, 15, 17, 17, 16, 15, 15, 16, 16, 15, 16, 16, 15, 15, 18, 17, 17, 15, 16, 16, 14, 17, 15, 19, 16, 15, 17, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 402 320 [15, 18, 16, 15, 16, 16, 15, 16, 19, 15, 15, 15, 18, 15, 17, 15, 15, 15, 15, 15, 15, 15, 15, 18, 15, 15, 17, 16, 16, 16, 17, 16, 16, 15, 16, 15, 15, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 402 360 [15, 17, 16, 14, 16, 16, 20, 16, 16, 16, 16, 17, 15, 15, 17, 16, 17, 14, 16, 14, 15, 15, 16, 17, 16, 15, 15, 16, 17, 14, 14, 16, 14, 14, 18, 15, 20, 16, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 403
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 402 400 [15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 403
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 403 0 [17, 16, 16, 16, 14, 16, 16, 15, 14, 16, 17, 18, 16, 15, 14, 16, 20, 15, 15, 16, 17, 17, 16, 17, 14, 15, 15, 15, 15, 17, 17, 14, 15, 16, 14, 15, 15, 14, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 403 40 [14, 20, 15, 17, 16, 15, 14, 16, 14, 16, 17, 18, 15, 22, 16, 15, 15, 15, 19, 15, 17, 15, 15, 17, 14, 15, 16, 17, 17, 16, 17, 15, 16, 15, 14, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 403 80 [17, 16, 15, 15, 15, 16, 15, 17, 16, 16, 14, 15, 16, 14, 17, 17, 15, 15, 16, 16, 15, 15, 16, 14, 18, 16, 17, 16, 14, 14, 14, 16, 15, 16, 16, 16, 16, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 403 120 [18, 14, 19, 15, 17, 16, 14, 15, 17, 16, 17, 15, 17, 16, 16, 15, 14, 15, 16, 16, 15, 15, 15, 16, 14, 15, 17, 15, 16, 15, 16, 16, 14, 16, 17, 15, 16, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 403 160 [18, 14, 15, 19, 19, 16, 19, 15, 15, 15, 15, 15, 17, 18, 18, 15, 18, 16, 17, 14, 16, 16, 15, 14, 17, 17, 16, 17, 16, 16, 17, 16, 16, 15, 17, 16, 15, 15, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 403 200 [15, 17, 16, 20, 14, 16, 15, 16, 17, 15, 17, 15, 14, 15, 15, 17, 16, 15, 16, 14, 17, 17, 14, 15, 18, 14, 14, 16, 15, 15, 15, 14, 17, 16, 17, 18, 15, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 403 240 [16, 16, 15, 16, 16, 16, 15, 17, 15, 16, 16, 16, 16, 16, 16, 18, 15, 14, 15, 15, 15, 15, 16, 15, 20, 15, 15, 16, 14, 14, 15, 17, 15, 14, 16, 16, 18, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 403 280 [15, 16, 17, 16, 17, 17, 16, 17, 15, 16, 14, 14, 15, 16, 15, 16, 16, 16, 18, 16, 15, 17, 18, 16, 16, 14, 18, 16, 17, 16, 19, 16, 17, 15, 15, 16, 17, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 403 320 [15, 16, 18, 17, 15, 16, 15, 16, 16, 15, 16, 16, 14, 17, 16, 16, 15, 16, 15, 16, 16, 16, 14, 16, 15, 16, 16, 15, 16, 15, 16, 15, 17, 16, 17, 17, 16, 15, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 403 360 [16, 18, 18, 16, 15, 15, 16, 16, 18, 15, 14, 18, 17, 16, 16, 16, 16, 16, 16, 15, 15, 17, 17, 15, 15, 17, 15, 15, 16, 16, 15, 15, 17, 17, 16, 16, 16, 15, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 404
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 403 400 [14, 16, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 404
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 404 0 [17, 16, 14, 15, 16, 16, 16, 17, 16, 15, 15, 16, 17, 15, 15, 18, 16, 16, 16, 15, 18, 16, 17, 17, 16, 15, 15, 16, 15, 16, 19, 17, 17, 16, 17, 15, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 404 40 [15, 19, 15, 18, 16, 16, 16, 15, 14, 16, 14, 14, 15, 15, 17, 17, 16, 15, 14, 14, 16, 16, 16, 16, 18, 15, 15, 16, 17, 17, 15, 15, 15, 16, 16, 16, 15, 17, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 404 80 [16, 16, 15, 15, 18, 18, 16, 15, 16, 15, 16, 16, 15, 16, 17, 15, 16, 17, 18, 16, 19, 16, 16, 16, 16, 16, 15, 15, 15, 15, 16, 14, 16, 18, 14, 14, 16, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 404 120 [14, 16, 15, 14, 15, 16, 17, 17, 16, 15, 16, 15, 16, 16, 17, 17, 15, 15, 17, 19, 15, 17, 18, 16, 17, 15, 16, 15, 15, 17, 16, 17, 18, 15, 15, 17, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 404 160 [18, 17, 15, 15, 16, 18, 16, 15, 13, 16, 16, 19, 15, 17, 15, 15, 16, 16, 18, 16, 15, 18, 16, 19, 13, 14, 15, 15, 16, 17, 13, 15, 18, 16, 17, 17, 16, 17, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 404 200 [16, 16, 16, 16, 15, 19, 17, 16, 14, 16, 16, 15, 20, 16, 18, 19, 19, 17, 17, 14, 16, 18, 15, 16, 16, 15, 20, 15, 14, 15, 16, 15, 17, 16, 15, 15, 15, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 404 240 [15, 18, 16, 14, 19, 15, 16, 15, 17, 15, 17, 21, 15, 16, 16, 18, 18, 16, 18, 14, 16, 14, 18, 17, 14, 19, 17, 16, 18, 16, 17, 16, 15, 18, 17, 16, 16, 17, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 404 280 [14, 16, 17, 18, 14, 15, 16, 16, 16, 17, 15, 16, 17, 18, 16, 18, 20, 15, 16, 15, 15, 17, 15, 15, 14, 18, 17, 16, 16, 16, 16, 18, 15, 16, 16, 16, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 404 320 [16, 17, 15, 16, 15, 16, 16, 16, 16, 17, 15, 15, 17, 15, 16, 16, 19, 16, 19, 16, 18, 15, 15, 16, 16, 17, 15, 15, 15, 14, 15, 14, 17, 14, 17, 16, 16, 15, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 404 360 [17, 14, 16, 14, 14, 14, 16, 16, 18, 15, 15, 15, 17, 15, 14, 16, 16, 16, 17, 19, 16, 18, 15, 14, 14, 16, 15, 14, 18, 16, 16, 15, 16, 17, 17, 16, 17, 15, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 405
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 404 400 [17, 13, 14, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 405
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 405 0 [15, 17, 14, 15, 16, 16, 16, 17, 14, 16, 16, 16, 15, 16, 16, 18, 17, 16, 19, 19, 15, 15, 16, 16, 17, 15, 17, 17, 15, 17, 18, 16, 16, 16, 17, 15, 16, 15, 21, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 405 40 [17, 15, 16, 15, 16, 17, 14, 16, 17, 15, 16, 16, 14, 16, 15, 16, 16, 15, 17, 15, 15, 16, 15, 15, 15, 16, 18, 15, 17, 16, 14, 14, 15, 17, 16, 14, 14, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 405 80 [16, 18, 16, 15, 15, 16, 16, 18, 16, 17, 16, 16, 17, 15, 16, 16, 15, 17, 15, 16, 16, 16, 15, 18, 15, 18, 17, 16, 15, 16, 15, 18, 15, 16, 16, 17, 14, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 405 120 [16, 16, 18, 15, 15, 14, 16, 14, 15, 18, 14, 17, 14, 16, 15, 18, 14, 15, 16, 15, 14, 15, 16, 16, 15, 16, 17, 17, 18, 15, 15, 15, 18, 15, 15, 16, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 405 160 [19, 15, 15, 15, 17, 15, 16, 17, 15, 16, 16, 17, 18, 17, 14, 14, 17, 14, 14, 15, 16, 15, 16, 16, 15, 16, 15, 16, 17, 16, 16, 14, 13, 16, 17, 15, 17, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 405 200 [16, 15, 15, 17, 18, 15, 18, 16, 15, 17, 17, 15, 15, 16, 17, 16, 16, 16, 16, 16, 14, 20, 15, 19, 16, 16, 15, 17, 19, 15, 14, 15, 15, 16, 14, 14, 14, 18, 14, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 405 240 [14, 14, 15, 16, 15, 18, 16, 15, 16, 16, 17, 18, 16, 15, 15, 19, 16, 16, 15, 16, 18, 15, 16, 15, 16, 16, 16, 16, 15, 16, 16, 18, 16, 15, 15, 15, 15, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 405 280 [17, 15, 17, 17, 15, 17, 15, 14, 17, 22, 14, 14, 17, 16, 16, 14, 14, 16, 18, 16, 15, 14, 15, 15, 14, 17, 15, 17, 14, 16, 14, 16, 15, 17, 14, 14, 16, 18, 14, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 405 320 [17, 16, 17, 15, 15, 16, 17, 17, 17, 15, 15, 15, 16, 16, 16, 16, 16, 16, 15, 16, 16, 16, 19, 18, 16, 16, 17, 16, 15, 17, 17, 16, 14, 18, 16, 19, 18, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 400
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 405 360 [14, 16, 15, 16, 18, 16, 19, 15, 18, 18, 14, 17, 15, 15, 15, 15, 15, 15, 14, 17, 14, 15, 16, 16, 15, 15, 17, 15, 14, 17, 16, 15, 16, 15, 16, 15, 19, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h400 : y < 406
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 405 400 [19, 15, 16, 13, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
