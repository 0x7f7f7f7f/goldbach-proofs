import Conjectures.GaussianBeal.QuinticSevenInner.Gates

namespace QSI

def rowsL16 : List Nat := [362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372]

set_option maxHeartbeats 0 in
theorem rowsOK16 : ∀ t ∈ rowsL16, RowGood t := by
  refine fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fc ?_ <| fa0
  · -- row 362
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 362 0 [21, 15, 15, 14, 19, 17, 15, 15, 19, 15, 14, 17, 18, 17, 16, 15, 17, 16, 15, 16, 15, 15, 14, 15, 14, 15, 16, 15, 16, 16, 16, 15, 15, 15, 20, 17, 22, 14, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 362 40 [16, 16, 17, 13, 16, 15, 16, 18, 18, 16, 14, 13, 14, 16, 15, 16, 14, 15, 15, 19, 16, 15, 15, 16, 16, 17, 16, 17, 14, 16, 14, 14, 15, 16, 16, 16, 18, 17, 15, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 362 80 [16, 15, 16, 16, 16, 15, 15, 17, 15, 14, 18, 17, 16, 16, 14, 15, 19, 14, 14, 19, 16, 18, 15, 14, 14, 16, 16, 15, 17, 17, 20, 15, 15, 15, 15, 15, 16, 18, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 362 120 [17, 15, 17, 17, 14, 17, 15, 14, 15, 15, 18, 19, 14, 16, 16, 18, 18, 15, 17, 17, 16, 16, 15, 17, 15, 14, 17, 15, 17, 15, 15, 15, 18, 18, 16, 15, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 362 160 [15, 15, 17, 17, 16, 16, 18, 21, 15, 17, 16, 17, 15, 14, 15, 16, 15, 15, 15, 16, 14, 16, 15, 15, 16, 19, 16, 15, 14, 17, 15, 18, 14, 17, 16, 18, 18, 16, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 362 200 [17, 16, 15, 15, 15, 15, 15, 15, 17, 15, 14, 15, 18, 17, 17, 14, 14, 16, 15, 18, 15, 15, 16, 15, 15, 15, 15, 17, 16, 15, 15, 16, 17, 15, 14, 16, 19, 14, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 362 240 [18, 17, 16, 15, 14, 17, 16, 15, 18, 15, 15, 16, 16, 17, 14, 15, 16, 17, 17, 17, 15, 16, 15, 15, 17, 16, 15, 17, 15, 15, 16, 17, 15, 17, 17, 17, 17, 14, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 362 280 [15, 14, 19, 18, 15, 17, 16, 16, 15, 15, 15, 15, 16, 15, 17, 15, 16, 18, 19, 16, 15, 16, 17, 17, 17, 14, 15, 16, 16, 17, 18, 19, 15, 17, 15, 14, 20, 16, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 362 320 [17, 16, 15, 14, 15, 14, 20, 16, 15, 17, 14, 15, 14, 14, 18, 19, 15, 16, 16, 14, 15, 14, 14, 14, 14, 16, 15, 16, 16, 18, 15, 16, 15, 16, 14, 17, 14, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 363
    · exact chkR_good' (L := 3) gsOK
        (show chkR gs 362 360 [16, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 363
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 363 0 [19, 15, 16, 17, 19, 15, 15, 16, 16, 14, 16, 18, 17, 16, 16, 17, 14, 16, 15, 17, 18, 14, 17, 15, 14, 16, 15, 15, 16, 14, 15, 14, 16, 15, 17, 14, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 363 40 [14, 15, 15, 15, 16, 20, 16, 14, 15, 15, 14, 16, 19, 19, 17, 15, 18, 16, 17, 16, 17, 16, 16, 16, 17, 16, 15, 15, 16, 14, 15, 16, 15, 15, 15, 15, 17, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 363 80 [16, 16, 15, 16, 15, 16, 15, 15, 14, 15, 14, 18, 15, 14, 14, 16, 16, 15, 15, 16, 18, 14, 16, 20, 16, 16, 16, 19, 16, 15, 14, 15, 17, 15, 21, 15, 15, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 363 120 [18, 15, 15, 17, 16, 17, 15, 15, 15, 15, 15, 16, 16, 15, 14, 18, 15, 15, 16, 15, 17, 17, 15, 17, 16, 15, 20, 17, 14, 16, 15, 15, 15, 17, 15, 17, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 363 160 [16, 15, 16, 14, 16, 15, 15, 16, 19, 16, 14, 16, 16, 16, 18, 17, 15, 18, 15, 18, 18, 20, 14, 16, 16, 15, 16, 16, 16, 16, 15, 16, 16, 16, 18, 17, 14, 18, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 363 200 [15, 18, 15, 14, 14, 15, 15, 17, 17, 14, 17, 16, 16, 18, 16, 17, 16, 14, 15, 16, 16, 14, 16, 15, 15, 15, 15, 16, 14, 17, 18, 17, 14, 15, 16, 19, 18, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 363 240 [18, 16, 16, 16, 21, 16, 16, 16, 15, 16, 17, 15, 16, 18, 16, 17, 17, 17, 15, 17, 15, 14, 16, 16, 15, 14, 14, 17, 15, 16, 19, 15, 16, 16, 14, 16, 15, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 363 280 [18, 15, 16, 15, 15, 16, 16, 16, 14, 15, 16, 17, 17, 14, 15, 16, 14, 17, 15, 16, 16, 16, 17, 15, 15, 16, 16, 15, 17, 15, 15, 17, 20, 15, 15, 15, 16, 18, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 363 320 [16, 14, 15, 15, 15, 14, 16, 16, 15, 17, 16, 18, 16, 16, 14, 16, 16, 14, 18, 17, 14, 15, 17, 14, 17, 13, 14, 16, 20, 16, 15, 15, 15, 18, 17, 15, 16, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 364
    · exact chkR_good' (L := 4) gsOK
        (show chkR gs 363 360 [15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 364
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 364 0 [15, 15, 15, 17, 15, 14, 16, 17, 17, 17, 16, 15, 16, 16, 19, 16, 18, 15, 17, 15, 15, 16, 16, 15, 16, 16, 15, 14, 16, 15, 14, 17, 15, 16, 16, 15, 15, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 364 40 [16, 15, 16, 17, 14, 16, 14, 15, 18, 18, 17, 17, 17, 19, 18, 17, 16, 16, 18, 14, 17, 15, 17, 16, 17, 15, 18, 15, 15, 17, 16, 14, 15, 16, 16, 15, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 364 80 [15, 17, 16, 15, 18, 15, 18, 15, 15, 16, 14, 14, 16, 15, 16, 16, 15, 17, 16, 14, 15, 16, 17, 16, 17, 20, 15, 14, 15, 17, 14, 17, 16, 17, 15, 21, 16, 13, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 364 120 [14, 18, 17, 17, 15, 14, 18, 15, 15, 15, 19, 17, 17, 14, 15, 18, 18, 15, 17, 14, 15, 15, 15, 16, 15, 15, 16, 16, 15, 15, 15, 14, 15, 18, 13, 16, 14, 17, 17, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 364 160 [15, 16, 16, 15, 16, 16, 15, 15, 15, 17, 16, 14, 15, 14, 16, 15, 17, 14, 14, 15, 17, 15, 16, 16, 18, 15, 16, 18, 15, 16, 18, 16, 18, 15, 15, 16, 19, 15, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 364 200 [16, 17, 15, 15, 17, 16, 13, 18, 16, 16, 15, 15, 15, 15, 16, 16, 18, 16, 15, 15, 16, 15, 15, 17, 14, 16, 16, 17, 17, 15, 16, 16, 14, 16, 16, 19, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 364 240 [15, 18, 19, 17, 16, 16, 15, 16, 15, 15, 15, 16, 17, 17, 16, 15, 16, 15, 15, 16, 15, 15, 15, 15, 15, 15, 15, 14, 17, 17, 16, 17, 18, 15, 16, 15, 15, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 364 280 [16, 17, 14, 15, 16, 15, 16, 15, 16, 16, 15, 16, 14, 16, 17, 17, 15, 15, 17, 15, 15, 16, 15, 15, 19, 16, 15, 17, 17, 15, 15, 17, 16, 17, 16, 15, 15, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 364 320 [15, 18, 15, 18, 18, 14, 16, 16, 14, 15, 16, 15, 15, 14, 14, 15, 16, 15, 15, 14, 15, 16, 18, 15, 15, 17, 17, 15, 15, 14, 15, 13, 15, 18, 16, 16, 17, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 365
    · exact chkR_good' (L := 5) gsOK
        (show chkR gs 364 360 [17, 16, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 365
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 365 0 [15, 16, 17, 16, 15, 16, 17, 15, 15, 16, 19, 15, 17, 15, 18, 16, 14, 18, 16, 17, 15, 15, 16, 16, 18, 16, 15, 15, 16, 17, 15, 14, 17, 15, 14, 18, 15, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 365 40 [15, 16, 17, 14, 17, 15, 16, 16, 15, 15, 16, 16, 20, 16, 15, 16, 15, 16, 16, 16, 15, 15, 13, 16, 15, 15, 13, 14, 17, 15, 15, 16, 17, 16, 14, 18, 15, 14, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 365 80 [15, 16, 15, 15, 16, 15, 14, 16, 14, 15, 16, 16, 14, 17, 15, 15, 15, 15, 16, 14, 16, 18, 16, 15, 15, 16, 16, 15, 17, 18, 18, 15, 15, 15, 19, 15, 14, 17, 16, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 365 120 [17, 16, 14, 17, 15, 14, 16, 15, 14, 15, 15, 15, 16, 17, 18, 15, 19, 16, 15, 14, 14, 17, 16, 15, 17, 15, 15, 15, 15, 15, 17, 17, 16, 16, 16, 17, 17, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 365 160 [17, 16, 16, 17, 16, 15, 15, 15, 15, 17, 16, 17, 15, 17, 17, 16, 15, 17, 14, 14, 17, 15, 16, 14, 19, 17, 16, 18, 14, 17, 16, 15, 15, 15, 15, 15, 14, 18, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 365 200 [15, 18, 16, 18, 20, 15, 15, 15, 17, 17, 14, 17, 20, 16, 18, 17, 16, 18, 15, 17, 16, 15, 16, 15, 18, 16, 19, 16, 16, 17, 16, 17, 16, 14, 15, 15, 15, 17, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 365 240 [14, 15, 17, 16, 15, 17, 15, 16, 15, 14, 14, 20, 16, 15, 15, 15, 17, 15, 18, 15, 16, 15, 20, 15, 15, 15, 16, 15, 15, 17, 17, 16, 15, 17, 15, 16, 16, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 365 280 [17, 15, 16, 17, 15, 15, 15, 16, 16, 15, 15, 17, 16, 17, 19, 18, 15, 16, 19, 15, 15, 15, 16, 20, 17, 14, 15, 17, 15, 15, 14, 16, 14, 15, 20, 19, 16, 16, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 365 320 [14, 16, 15, 16, 17, 17, 16, 17, 15, 16, 15, 17, 15, 17, 16, 16, 15, 15, 15, 16, 15, 15, 16, 14, 16, 19, 15, 19, 17, 15, 15, 14, 15, 17, 17, 19, 17, 16, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 366
    · exact chkR_good' (L := 6) gsOK
        (show chkR gs 365 360 [14, 15, 15, 17, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 366
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 366 0 [16, 15, 16, 16, 15, 15, 14, 15, 17, 15, 17, 15, 16, 16, 15, 16, 15, 14, 15, 15, 15, 18, 16, 17, 14, 17, 15, 15, 16, 15, 17, 18, 16, 18, 15, 15, 16, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 366 40 [16, 16, 15, 16, 15, 14, 16, 15, 16, 14, 16, 15, 17, 14, 14, 15, 15, 14, 18, 15, 14, 15, 16, 15, 16, 16, 13, 14, 14, 14, 15, 15, 14, 15, 16, 16, 17, 14, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 366 80 [15, 14, 16, 15, 15, 15, 18, 16, 17, 18, 17, 16, 17, 15, 15, 17, 16, 15, 14, 17, 17, 16, 18, 16, 16, 14, 14, 22, 16, 17, 15, 14, 14, 15, 16, 15, 16, 15, 14, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 366 120 [17, 16, 16, 14, 17, 20, 15, 15, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 13, 15, 17, 14, 16, 17, 16, 17, 15, 17, 13, 16, 16, 15, 16, 16, 16, 17, 17, 16, 18, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 366 160 [16, 16, 16, 16, 15, 18, 16, 17, 17, 15, 20, 15, 15, 15, 16, 17, 14, 17, 15, 15, 17, 16, 15, 16, 15, 15, 17, 15, 15, 15, 17, 14, 17, 14, 15, 16, 17, 15, 22, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 366 200 [14, 17, 15, 19, 16, 18, 16, 15, 16, 17, 17, 16, 17, 20, 19, 16, 18, 15, 16, 17, 15, 18, 17, 16, 16, 15, 18, 14, 14, 16, 15, 15, 15, 18, 15, 17, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 366 240 [14, 18, 15, 16, 16, 16, 14, 16, 14, 15, 17, 15, 15, 18, 15, 16, 15, 17, 16, 16, 14, 16, 17, 15, 15, 17, 18, 17, 17, 17, 18, 18, 18, 17, 16, 19, 16, 16, 17, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 366 280 [17, 16, 16, 15, 16, 16, 18, 15, 15, 16, 15, 15, 16, 15, 16, 15, 16, 16, 16, 15, 15, 14, 15, 16, 15, 18, 15, 15, 17, 15, 15, 14, 14, 16, 15, 15, 16, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 366 320 [16, 20, 16, 15, 17, 15, 17, 15, 21, 16, 17, 18, 17, 15, 15, 17, 17, 16, 17, 15, 16, 18, 15, 16, 16, 17, 15, 15, 17, 16, 14, 16, 18, 17, 17, 16, 17, 17, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 367
    · exact chkR_good' (L := 7) gsOK
        (show chkR gs 366 360 [15, 17, 15, 16, 16, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 367
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 367 0 [14, 15, 17, 15, 15, 17, 16, 16, 16, 16, 16, 15, 15, 16, 17, 15, 16, 15, 16, 17, 18, 16, 15, 15, 16, 17, 16, 19, 15, 15, 15, 15, 17, 15, 14, 18, 16, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 367 40 [16, 17, 17, 15, 17, 15, 14, 16, 16, 16, 15, 16, 15, 17, 15, 16, 16, 16, 15, 16, 17, 15, 16, 16, 15, 15, 15, 14, 15, 14, 15, 15, 17, 16, 16, 17, 14, 15, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 367 80 [17, 17, 15, 15, 15, 16, 16, 16, 16, 15, 17, 20, 15, 19, 16, 16, 16, 16, 16, 14, 17, 15, 17, 19, 16, 17, 14, 16, 17, 14, 18, 16, 15, 15, 18, 17, 16, 13, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 367 120 [16, 14, 14, 14, 17, 15, 15, 14, 16, 16, 18, 18, 15, 15, 15, 16, 16, 15, 15, 16, 16, 17, 21, 16, 17, 15, 14, 17, 17, 15, 17, 15, 15, 14, 19, 16, 16, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 367 160 [16, 15, 16, 17, 15, 16, 16, 15, 15, 17, 16, 15, 16, 15, 16, 14, 15, 15, 17, 16, 14, 17, 15, 17, 15, 19, 14, 15, 14, 15, 15, 16, 15, 14, 18, 18, 16, 16, 13, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 367 200 [17, 15, 15, 17, 17, 15, 14, 15, 17, 16, 16, 16, 16, 17, 15, 18, 19, 17, 18, 15, 16, 14, 17, 16, 23, 17, 14, 16, 16, 13, 16, 15, 19, 16, 15, 16, 14, 17, 13, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 367 240 [18, 18, 15, 16, 15, 16, 16, 14, 16, 16, 16, 15, 18, 15, 15, 14, 16, 16, 17, 14, 17, 16, 15, 16, 16, 16, 16, 16, 15, 16, 16, 15, 16, 18, 15, 14, 19, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 367 280 [17, 16, 14, 16, 16, 16, 16, 15, 18, 20, 14, 17, 16, 16, 16, 16, 15, 15, 15, 14, 15, 16, 15, 16, 15, 15, 17, 16, 15, 15, 15, 17, 15, 15, 17, 15, 15, 17, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 367 320 [16, 16, 18, 16, 16, 16, 15, 18, 16, 16, 16, 15, 16, 16, 18, 16, 18, 17, 16, 16, 15, 18, 16, 15, 16, 15, 18, 15, 15, 16, 14, 15, 16, 15, 18, 16, 15, 18, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 368
    · exact chkR_good' (L := 8) gsOK
        (show chkR gs 367 360 [17, 16, 17, 15, 17, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 368
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 368 0 [17, 17, 15, 17, 16, 16, 15, 18, 18, 17, 16, 16, 17, 16, 16, 15, 17, 16, 17, 17, 16, 17, 15, 14, 16, 17, 16, 14, 15, 16, 16, 15, 15, 16, 13, 17, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 72
    · exact chkR_good' (L := 32) gsOK
        (show chkR gs 368 40 [16, 16, 16, 15, 15, 15, 15, 16, 17, 15, 16, 16, 14, 17, 18, 17, 15, 15, 15, 17, 17, 15, 17, 15, 15, 15, 14, 17, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h72 : y < 73
    · obtain rfl : y = 72 := by omega
      exact good_of_flags (n := 17) gsOK [(1351, 1351, 0, 0)]
        (by decide +kernel) (by decide +kernel)
    by_cases h73 : y < 113
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 368 73 [14, 18, 17, 15, 17, 17, 16, 17, 14, 17, 13, 15, 17, 18, 16, 15, 16, 14, 16, 16, 15, 16, 16, 16, 15, 17, 14, 17, 16, 17, 14, 16, 16, 15, 17, 15, 17, 15, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h113 : y < 153
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 368 113 [16, 16, 17, 15, 15, 15, 17, 15, 16, 15, 17, 14, 18, 15, 14, 16, 16, 15, 17, 16, 16, 15, 16, 17, 17, 15, 15, 15, 15, 15, 18, 14, 16, 17, 15, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h153 : y < 193
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 368 153 [16, 16, 17, 15, 16, 14, 16, 15, 16, 15, 15, 17, 16, 15, 15, 15, 17, 15, 14, 19, 15, 16, 17, 17, 15, 17, 16, 17, 16, 15, 15, 16, 15, 15, 18, 16, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h193 : y < 233
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 368 193 [15, 16, 14, 18, 18, 16, 14, 16, 14, 18, 15, 16, 15, 15, 17, 16, 16, 16, 16, 15, 18, 20, 14, 17, 15, 21, 16, 16, 18, 15, 16, 17, 17, 15, 14, 17, 14, 18, 15, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h233 : y < 273
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 368 233 [16, 18, 16, 17, 15, 15, 15, 17, 16, 16, 19, 17, 19, 14, 16, 15, 14, 16, 19, 18, 15, 17, 16, 15, 16, 15, 16, 16, 15, 15, 17, 15, 19, 15, 14, 14, 17, 15, 18, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h273 : y < 313
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 368 273 [15, 15, 15, 14, 14, 16, 16, 16, 17, 16, 15, 15, 16, 17, 15, 14, 15, 17, 16, 14, 17, 16, 15, 20, 16, 15, 15, 19, 17, 16, 14, 16, 16, 18, 17, 16, 15, 17, 13, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h313 : y < 353
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 368 313 [17, 16, 16, 16, 16, 18, 18, 14, 20, 15, 16, 15, 16, 16, 16, 17, 15, 17, 15, 14, 15, 15, 15, 16, 17, 14, 18, 16, 15, 15, 14, 16, 15, 15, 16, 15, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h353 : y < 369
    · exact chkR_good' (L := 16) gsOK
        (show chkR gs 368 353 [15, 17, 16, 15, 16, 17, 17, 14, 15, 16, 15, 19, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 369
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 369 0 [15, 15, 14, 19, 15, 15, 16, 19, 16, 14, 18, 15, 14, 15, 17, 15, 15, 14, 16, 16, 14, 15, 15, 16, 16, 21, 16, 13, 14, 18, 15, 17, 14, 16, 16, 15, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 369 40 [14, 18, 16, 16, 13, 15, 15, 16, 15, 15, 15, 16, 16, 17, 16, 15, 17, 16, 17, 17, 15, 16, 17, 15, 17, 15, 22, 15, 16, 16, 14, 16, 17, 14, 20, 16, 17, 15, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 369 80 [19, 15, 16, 15, 14, 16, 18, 15, 18, 15, 15, 16, 17, 15, 15, 17, 15, 16, 17, 15, 14, 15, 15, 16, 15, 15, 15, 16, 15, 16, 16, 15, 18, 19, 16, 15, 14, 15, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 369 120 [17, 15, 16, 15, 15, 18, 17, 16, 16, 16, 18, 16, 17, 16, 15, 15, 15, 16, 21, 14, 17, 15, 16, 16, 17, 15, 15, 16, 19, 14, 14, 16, 15, 17, 15, 15, 18, 14, 22, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 369 160 [14, 18, 14, 16, 16, 16, 15, 14, 16, 15, 16, 15, 14, 16, 14, 16, 17, 17, 16, 15, 17, 19, 15, 17, 15, 15, 17, 15, 18, 15, 17, 17, 15, 16, 15, 14, 18, 15, 17, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 369 200 [15, 18, 15, 15, 15, 17, 14, 15, 16, 14, 16, 14, 15, 16, 15, 14, 16, 14, 16, 15, 17, 15, 16, 14, 15, 15, 16, 14, 15, 18, 15, 16, 16, 16, 16, 16, 17, 15, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 369 240 [15, 18, 16, 17, 15, 15, 15, 17, 17, 17, 17, 18, 16, 14, 16, 14, 15, 15, 14, 19, 14, 16, 17, 16, 18, 15, 16, 15, 17, 16, 16, 18, 16, 16, 16, 16, 15, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 369 280 [16, 19, 14, 17, 14, 16, 18, 16, 14, 18, 16, 15, 17, 15, 15, 17, 16, 17, 15, 16, 18, 15, 16, 17, 21, 17, 15, 19, 17, 16, 17, 15, 18, 15, 16, 15, 17, 17, 18, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 369 320 [16, 14, 15, 16, 16, 15, 16, 15, 17, 16, 15, 16, 16, 17, 18, 18, 16, 18, 14, 14, 14, 15, 15, 15, 16, 14, 16, 16, 15, 14, 16, 15, 15, 16, 14, 15, 16, 17, 18, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 370
    · exact chkR_good' (L := 10) gsOK
        (show chkR gs 369 360 [16, 19, 16, 17, 18, 14, 14, 16, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 370
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 370 0 [15, 16, 15, 16, 18, 14, 17, 14, 17, 18, 16, 16, 15, 18, 15, 16, 16, 15, 16, 16, 16, 15, 16, 16, 15, 14, 16, 15, 15, 17, 18, 15, 14, 15, 16, 16, 16, 17, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 370 40 [15, 14, 17, 15, 15, 15, 16, 18, 15, 15, 14, 13, 14, 17, 16, 15, 15, 18, 16, 18, 14, 15, 14, 16, 18, 16, 17, 15, 16, 16, 15, 14, 18, 15, 16, 19, 17, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 370 80 [15, 17, 15, 15, 18, 15, 16, 16, 17, 14, 14, 16, 17, 16, 16, 14, 17, 15, 16, 15, 16, 16, 17, 16, 16, 15, 16, 16, 16, 18, 15, 15, 20, 15, 17, 15, 16, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 370 120 [16, 18, 15, 15, 19, 15, 16, 14, 15, 17, 15, 15, 14, 15, 16, 17, 17, 15, 16, 16, 15, 16, 18, 16, 15, 15, 15, 14, 17, 16, 15, 15, 16, 16, 17, 14, 14, 17, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 370 160 [15, 15, 17, 16, 17, 14, 15, 16, 16, 16, 15, 14, 17, 15, 15, 18, 15, 16, 14, 17, 15, 15, 16, 14, 18, 16, 16, 18, 15, 15, 16, 17, 15, 16, 16, 15, 15, 18, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 370 200 [16, 14, 15, 17, 15, 15, 17, 15, 15, 15, 15, 15, 15, 16, 18, 17, 15, 15, 17, 15, 15, 16, 15, 17, 17, 17, 15, 15, 17, 18, 18, 18, 15, 15, 15, 17, 20, 15, 16, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 370 240 [16, 16, 16, 17, 15, 19, 17, 15, 17, 15, 16, 16, 18, 15, 14, 17, 16, 15, 18, 17, 16, 15, 15, 16, 15, 16, 14, 15, 13, 18, 17, 15, 15, 16, 19, 16, 15, 14, 16, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 370 280 [15, 13, 14, 15, 16, 15, 16, 14, 17, 16, 16, 16, 16, 16, 16, 16, 15, 18, 15, 15, 14, 19, 18, 14, 15, 14, 14, 17, 15, 15, 16, 18, 15, 16, 16, 15, 15, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 370 320 [17, 17, 16, 15, 18, 16, 16, 15, 17, 14, 15, 18, 15, 16, 17, 16, 15, 18, 14, 16, 17, 15, 14, 15, 18, 16, 20, 16, 14, 14, 15, 17, 16, 16, 16, 16, 13, 16, 20, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 371
    · exact chkR_good' (L := 11) gsOK
        (show chkR gs 370 360 [15, 16, 15, 18, 16, 16, 15, 14, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 371
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 371 0 [15, 23, 16, 16, 15, 14, 15, 14, 14, 18, 14, 14, 17, 14, 14, 17, 16, 16, 16, 18, 15, 15, 15, 16, 18, 17, 17, 15, 14, 15, 16, 15, 15, 14, 19, 15, 18, 16, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 371 40 [16, 16, 16, 19, 17, 16, 16, 15, 19, 16, 15, 13, 15, 17, 15, 14, 17, 16, 16, 14, 19, 16, 14, 15, 18, 16, 16, 17, 16, 15, 16, 15, 16, 14, 17, 14, 18, 15, 14, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 371 80 [16, 15, 15, 17, 18, 16, 15, 17, 17, 18, 17, 18, 15, 15, 15, 16, 16, 17, 16, 15, 15, 16, 15, 16, 15, 16, 17, 20, 17, 15, 16, 17, 14, 16, 18, 16, 17, 15, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 371 120 [17, 16, 15, 14, 15, 15, 15, 17, 20, 16, 18, 17, 14, 17, 15, 15, 15, 16, 15, 15, 15, 15, 15, 16, 15, 16, 15, 16, 15, 16, 14, 14, 19, 17, 16, 16, 18, 17, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 371 160 [16, 15, 15, 15, 16, 15, 16, 15, 16, 14, 13, 16, 15, 14, 16, 17, 14, 18, 16, 16, 16, 16, 16, 15, 16, 14, 15, 15, 16, 21, 16, 15, 15, 14, 15, 14, 15, 14, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 371 200 [14, 15, 19, 16, 17, 14, 18, 17, 16, 15, 16, 16, 16, 15, 15, 15, 15, 20, 16, 15, 17, 16, 14, 15, 15, 16, 15, 17, 15, 16, 15, 16, 17, 15, 15, 16, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 371 240 [15, 16, 17, 16, 14, 14, 15, 17, 15, 17, 17, 15, 16, 17, 16, 17, 18, 15, 16, 16, 16, 17, 19, 16, 15, 15, 15, 15, 16, 15, 16, 16, 15, 17, 16, 15, 17, 21, 15, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 371 280 [17, 17, 18, 14, 20, 16, 17, 14, 16, 14, 18, 14, 15, 16, 16, 16, 16, 16, 16, 16, 15, 16, 16, 17, 15, 14, 17, 15, 17, 15, 16, 15, 15, 15, 14, 18, 15, 17, 18, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 371 320 [16, 17, 16, 16, 16, 14, 17, 14, 17, 16, 15, 16, 17, 16, 19, 15, 17, 16, 16, 18, 20, 16, 14, 20, 16, 16, 14, 16, 15, 16, 16, 17, 16, 15, 16, 15, 16, 17, 15, 18] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 372
    · exact chkR_good' (L := 12) gsOK
        (show chkR gs 371 360 [15, 15, 17, 16, 16, 13, 16, 15, 15, 16, 15, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega
  · -- row 372
    intro y hy hN
    by_cases h0 : y < 40
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 372 0 [19, 13, 19, 17, 17, 16, 17, 15, 17, 15, 15, 15, 15, 15, 19, 15, 14, 15, 15, 15, 15, 15, 16, 16, 16, 17, 19, 17, 16, 16, 15, 15, 17, 16, 16, 16, 16, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h40 : y < 80
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 372 40 [15, 16, 15, 15, 14, 16, 16, 16, 20, 14, 17, 23, 15, 17, 16, 17, 16, 15, 19, 15, 14, 16, 15, 15, 18, 16, 15, 15, 16, 16, 17, 15, 14, 16, 16, 16, 14, 15, 14, 17] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h80 : y < 120
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 372 80 [16, 17, 15, 15, 16, 15, 19, 16, 17, 16, 14, 16, 16, 14, 16, 17, 20, 16, 16, 15, 17, 15, 17, 15, 16, 16, 15, 15, 16, 15, 13, 13, 16, 17, 16, 16, 15, 16, 17, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h120 : y < 160
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 372 120 [16, 15, 15, 14, 14, 15, 14, 16, 15, 15, 15, 16, 18, 15, 14, 16, 17, 16, 16, 15, 19, 19, 17, 13, 14, 17, 16, 20, 16, 15, 16, 15, 16, 15, 16, 15, 15, 16, 17, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h160 : y < 200
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 372 160 [15, 18, 16, 15, 17, 16, 16, 15, 14, 15, 15, 16, 15, 15, 15, 17, 14, 15, 17, 18, 16, 16, 16, 17, 15, 14, 17, 15, 15, 16, 15, 16, 15, 17, 16, 14, 17, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h200 : y < 240
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 372 200 [18, 16, 15, 16, 14, 16, 16, 17, 17, 16, 16, 17, 16, 15, 15, 15, 17, 19, 19, 18, 15, 18, 20, 19, 15, 16, 15, 16, 16, 15, 15, 15, 15, 17, 15, 17, 15, 16, 16, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h240 : y < 280
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 372 240 [16, 16, 16, 15, 16, 16, 16, 15, 15, 16, 15, 15, 16, 14, 16, 14, 16, 16, 16, 15, 16, 15, 19, 16, 16, 16, 15, 16, 18, 18, 17, 17, 16, 14, 16, 16, 17, 17, 16, 19] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h280 : y < 320
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 372 280 [17, 15, 15, 17, 16, 16, 15, 17, 16, 16, 15, 17, 15, 15, 13, 14, 18, 16, 16, 15, 16, 17, 15, 16, 14, 17, 17, 15, 17, 17, 16, 16, 15, 16, 15, 15, 14, 16, 19, 15] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h320 : y < 360
    · exact chkR_good' (L := 40) gsOK
        (show chkR gs 372 320 [15, 15, 15, 15, 14, 18, 14, 14, 17, 18, 17, 18, 15, 16, 20, 15, 15, 14, 18, 17, 16, 15, 15, 19, 17, 16, 16, 15, 16, 15, 16, 14, 17, 16, 16, 15, 16, 16, 15, 16] = true by decide +kernel)
        rfl y (by omega) (by omega)
    by_cases h360 : y < 373
    · exact chkR_good' (L := 13) gsOK
        (show chkR gs 372 360 [16, 15, 15, 15, 15, 14, 14, 15, 16, 17, 16, 16, 14] = true by decide +kernel)
        rfl y (by omega) (by omega)
    exfalso
    omega

end QSI
